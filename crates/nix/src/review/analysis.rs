//! Bind only after replay. A recipe has ordered local facts and an ordered
//! list of typed holes. Fill each hole with the *identity*, not the index,
//! of the referenced producer. Keep indices only for traversing the DAG.
use crate::{Edge, edge, lower};
use anyhow::{Result, ensure};
use naktam_core::objects::{Object, Objects};
use naktam_eval::{ContextText, Derivation, Frontier, Part, Ref};
use naktam_verify::Verified;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn digest(value: impl Serialize) -> Result<String> {
    let mut hash = Sha256::new();
    serde_json::to_writer(&mut hash, &value)?;
    Ok(format!("{:x}", hash.finalize()))
}

#[derive(Serialize, PartialEq, Debug)]
pub(super) enum Fact {
    Value(String),
    Literal(String),
    Store,
    Drv,
    Deferred(String),
    Output(String),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Target {
    Input(String),
    Node(usize),
}

#[derive(Default)]
pub(super) struct Recipe {
    pub fields: Vec<(String, Fact)>,
    pub links: Vec<(usize, Target)>,
    // Explanatory labels indexed by field slot, never part of the digest.
    pub operations: BTreeMap<usize, String>,
}

impl Recipe {
    // Text chunks belonging to one argument are contiguous. Use the actual
    // part position (including literals), not the ordinal among links.
    pub(super) fn link_positions(
        &self,
        frontier: bool,
    ) -> impl Iterator<Item = ((&str, usize), &Target)> {
        let mut start = 0;
        self.links.iter().map(move |(slot, target)| {
            let field = &self.fields[*slot].0;
            if frontier {
                return ((field.as_str(), *slot), target);
            }
            if self.fields[start].0 != *field {
                start = *slot;
                while start > 0 && self.fields[start - 1].0 == *field {
                    start -= 1;
                }
            }
            ((field.as_str(), slot - start), target)
        })
    }

    fn value(&mut self, field: impl Into<String>, value: impl ToString) {
        self.fields
            .push((field.into(), Fact::Value(value.to_string())));
    }

    fn link(&mut self, field: String, dep: Edge<'_>) {
        let (fact, target) = match dep {
            Edge::Deferred(k, name) => (Fact::Deferred(name.into()), Target::Input(k.into())),
            Edge::Source(k) => (Fact::Store, Target::Input(k.into())),
            Edge::Producer(r, output) => (
                output.map_or(Fact::Drv, |s| Fact::Output(s.into())),
                match r {
                    Ref::Node(i) => Target::Node(*i),
                    Ref::Input(k) => Target::Input(k.clone()),
                },
            ),
        };
        self.links.push((self.fields.len(), target));
        self.fields.push((field, fact));
    }

    fn text(&mut self, field: String, parts: &ContextText) {
        // Literal chunks are an interpolation detail. An empty argument is
        // still an argument, and a path-looking literal is never a link.
        let start = self.fields.len();
        for part in parts {
            if let Some(dep) = edge(part) {
                self.link(field.clone(), dep);
            } else if let Part::Literal(s) = part
                && !s.is_empty()
            {
                if self.fields.len() > start
                    && let Some((_, Fact::Literal(prev))) = self.fields.last_mut()
                {
                    prev.push_str(s);
                } else {
                    self.fields.push((field.clone(), Fact::Literal(s.clone())));
                }
            }
        }
        if self.fields.len() == start {
            self.fields.push((field, Fact::Literal(String::new())));
        }
    }

    fn producer(d: &Derivation) -> Result<Self> {
        let mut r = Self::default();
        r.value("name", &d.name);
        r.value("system", &d.system);
        for output in &d.outputs {
            r.value("output", output);
        }
        if let Some(hash) = &d.sha256 {
            r.value("sha256", hash);
        }
        if let Some(codec) = d.persistence {
            r.value("persistence", codec);
        }
        r.text("builder".into(), &d.builder);
        for (key, value) in &d.env {
            r.text(format!("env[{key:?}]"), value);
        }
        if let Some(w) = &d.workspace {
            r.value("workspace.result", &w.result);
            r.value("workspace.deferred", w.deferred);
            for (i, op) in w.operations.iter().enumerate() {
                let first = r.links.len();
                r.value(format!("workspace[{i}].op"), &op.op);
                for (j, arg) in op.arguments.iter().enumerate() {
                    r.text(format!("workspace[{i}].args[{j}]"), arg);
                }
                for (j, arg) in op.bindings.iter().enumerate() {
                    r.text(format!("workspace[{i}].bindings[{j}]"), arg);
                }
                for (slot, _) in &r.links[first..] {
                    let label = match (op.op.as_str(), op.arguments.first().map(Vec::as_slice)) {
                        ("run" | "capture", Some([Part::Literal(cmd)])) => {
                            format!("{} {cmd}", op.op)
                        }
                        _ => op.op.clone(),
                    };
                    r.operations.insert(*slot, label);
                }
            }
        }
        for (i, arg) in d.args.iter().enumerate() {
            r.text(format!("args[{i}]"), arg);
        }
        if let Some(p) = &d.published {
            for arg in &p.args {
                r.value("published.arg", arg);
            }
            r.value(
                "published.image",
                format!("{:x}", Sha256::digest(p.image_bytes())),
            );
        }
        if let Some(image) = &d.image {
            r.value("image", format!("{:x}", Sha256::digest(image)));
        }
        if let Some(native) = &d.native {
            r.value("native.generator", native.generator);
            for (i, capture) in native.captures.iter().enumerate() {
                r.link(format!("native.captures[{i}]"), capture.into());
            }
            r.value("native.code", digest(native.code())?);
        }
        Ok(r)
    }

    fn frontier(&mut self, f: &Frontier) {
        match f {
            Frontier::ReadText(e) => self.link("readText".into(), e.into()),
            Frontier::ReadBytes(e) => self.link("readBytes".into(), e.into()),
            Frontier::ReadMember { root, parts } => {
                self.link("readMember".into(), root.into());
                self.value("member.path", parts.join("/"));
            }
            Frontier::Independent(fs) => {
                self.value("independent", fs.len());
                for child in fs {
                    self.frontier(child);
                }
            }
        }
    }
}

pub(super) struct Producer {
    pub name: String,
    pub id: String,
    pub body: Recipe,
    // Lexical export order, outside the identity digest.
    pub aliases: Vec<String>,
}

pub struct Construction {
    pub(super) inputs: Objects,
    pub(super) nodes: Vec<Producer>,
    pub(super) exports: BTreeMap<String, Recipe>,
    pub(super) generator: Option<Recipe>,
    pub(super) frontier: Option<Recipe>,
}

#[derive(Serialize, PartialEq)]
pub(super) enum Identity<'a> {
    Producer(&'a str),
    Symbolic(&'a str),
    External(&'a str),
}

impl Construction {
    pub(super) fn identity<'a>(&'a self, t: &'a Target) -> Identity<'a> {
        match t {
            Target::Node(i) => Identity::Producer(&self.nodes[*i].id),
            Target::Input(k) => match &self.inputs[k] {
                Object::Drv(path) if path.is_empty() => Identity::Symbolic(k),
                // The edge already carries its kind and final selector. A
                // preselected Store and the same selection on a Drv must
                // agree, without dropping any intermediate selectors.
                Object::Drv(path) | Object::Store(path) | Object::Output { drv: path, .. } => {
                    Identity::External(path)
                }
            },
        }
    }
}

/// Compare bound constructions, not raw source or the lossy graph wire format.
/// No resolution of Store paths (even recursive selectors) is necessary.
pub fn analyze(program: &Verified, inputs: &Objects) -> Result<Construction> {
    let graph = lower(program)?;
    ensure!(
        graph.inputs.keys().eq(inputs.keys())
            && inputs
                .iter()
                .all(|(k, v)| program.stores().get(k) == v.store_input().as_ref()),
        "bindings do not match verified input shape"
    );
    let mut result = Construction {
        inputs: inputs.clone(),
        nodes: Vec::new(),
        exports: BTreeMap::new(),
        generator: graph.generator.as_ref().map(Recipe::producer).transpose()?,
        frontier: graph.deferred.as_ref().map(|f| {
            let mut r = Recipe::default();
            r.frontier(f);
            r
        }),
    };
    for d in graph.nodes {
        let body = Recipe::producer(&d)?;
        let deps: Vec<_> = body.links.iter().map(|(_, t)| result.identity(t)).collect();
        let id = digest((&body.fields, deps))?;
        result.nodes.push(Producer {
            name: d.name,
            id,
            body,
            aliases: Vec::new(),
        });
    }
    for (name, export) in graph.outputs {
        let mut r = Recipe::default();
        r.link("export".into(), Edge::from(&export));
        if let Target::Node(i) = r.links[0].1 {
            result.nodes[i].aliases.push(name.clone());
        }
        result.exports.insert(name, r);
    }
    Ok(result)
}
