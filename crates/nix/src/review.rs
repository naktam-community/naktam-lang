//! Pure, export-rooted construction comparison. The first differing local
//! fact is a witness, not a claim about runtime references or store paths.
mod analysis;
pub mod why;
pub use analysis::{Construction, analyze};
use analysis::{Fact, Identity, Recipe, Target};
use naktam_core::objects::Object;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

#[derive(Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Added,
    Removed,
    DirectlyChanged,
    TransitivelyAffected,
    Unchanged,
    Unresolved,
}
use Status::*;

#[derive(Serialize)]
pub struct Change {
    pub status: Status,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub difference: Option<Difference>,
}

#[derive(Serialize)]
pub struct Difference {
    pub field: String,
    pub before: String,
    pub after: String,
}

#[derive(Serialize)]
pub struct Deferred {
    pub frontier: Change,
    pub generator: Change,
    pub exports: Status,
}

#[derive(Serialize)]
pub struct Report {
    pub inputs: BTreeMap<String, Change>,
    pub exports: BTreeMap<String, Change>,
    pub sharing: Vec<Difference>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub deferred: Option<Deferred>,
}

fn status(status: Status) -> Change {
    Change {
        status,
        path: vec![],
        difference: None,
    }
}

fn keys<'a, T>(a: &'a BTreeMap<String, T>, b: &'a BTreeMap<String, T>) -> BTreeSet<&'a String> {
    a.keys().chain(b.keys()).collect()
}

fn describe(f: &Fact) -> String {
    match f {
        Fact::Value(s) => s.clone(),
        Fact::Literal(s) => format!("{s:?}"),
        Fact::Store => "Store".into(),
        Fact::Drv => "Drv".into(),
        Fact::Output(s) => format!("Drv^{s}"),
    }
}

fn local(a: &Recipe, b: &Recipe) -> Option<Difference> {
    let i = a
        .fields
        .iter()
        .zip(&b.fields)
        .take_while(|(x, y)| x == y)
        .count();
    let x = a.fields.get(i);
    let y = b.fields.get(i);
    if x == y {
        return None;
    }
    let field = match (x, y) {
        (Some((k, _)), Some((l, _))) if k != l => format!("{k} → {l}"),
        _ => x.or(y).unwrap().0.clone(),
    };
    let show =
        |v: Option<&(String, Fact)>| v.map_or_else(|| "(absent)".into(), |(_, f)| describe(f));
    Some(Difference {
        field,
        before: show(x),
        after: show(y),
    })
}

fn input_label(obj: &Object) -> String {
    match obj {
        Object::Drv(path) if path.is_empty() => "symbolic Drv".into(),
        Object::Drv(path) => format!("drv:{path}"),
        Object::Store(path) => format!("store:{path}"),
        Object::Output { drv, name } => format!("drv:{drv}^{name}"),
    }
}

impl Construction {
    // Use names only to explain a match, never as producer identities.
    fn alias(&self, i: usize, kind: &Fact) -> Option<&str> {
        // Prefer a producer export. If only selections are exported, never
        // label a use of one output with an alias for a sibling output.
        let mut selection = None;
        for (name, r) in &self.exports {
            if matches!(r.links[0].1, Target::Node(j) if j == i) {
                let exported = &r.fields[0].1;
                if matches!(exported, Fact::Drv) {
                    return Some(name);
                }
                if exported == kind && selection.is_none() {
                    selection = Some(name.as_str());
                }
            }
        }
        selection
    }

    fn label(&self, t: &Target, kind: &Fact) -> String {
        match t {
            Target::Input(k) => format!("input {k} ({})", input_label(&self.inputs[k])),
            Target::Node(i) => self.alias(*i, kind).unwrap_or(&self.nodes[*i].name).into(),
        }
    }

    fn retains(&self, other: &Self, i: usize) -> bool {
        self.exports.iter().any(|(name, r)| {
            matches!(r.links[0].1, Target::Node(j) if j == i)
                && other.exports.get(name).is_some_and(|r| {
                    other.identity(&r.links[0].1) == Identity::Producer(&self.nodes[i].id)
                })
        })
    }
}

struct Comparison<'a> {
    left: &'a Construction,
    right: &'a Construction,
}

impl<'a> Comparison<'a> {
    fn compare(&self, a: Option<&'a Recipe>, b: Option<&'a Recipe>, export: bool) -> Change {
        let (Some(mut a), Some(mut b)) = (a, b) else {
            return status(if a.is_none() { Added } else { Removed });
        };
        let (l, r) = (self.left, self.right);
        let mut path = Vec::new();
        let mut root = export;
        // Descend through the first different structural identity, skipping
        // entire equal subgraphs. An export wrapper is not itself a producer.
        let difference = loop {
            if let Some(d) = local(a, b) {
                break d;
            }
            // Prefer a direct redirect over a simultaneous change farther
            // down another branch, independent of argument ordering.
            let Some((indirect, slot, x, y)) = a
                .links
                .iter()
                .zip(&b.links)
                .filter(|((_, x), (_, y))| l.identity(x) != r.identity(y))
                .map(|((slot, x), (_, y))| {
                    // An exported producer which still exists on the other
                    // side points to a redirect, not an edit to its recipe.
                    let indirect = !root
                        && match (x, y) {
                            (Target::Node(i), Target::Node(j)) => {
                                !(l.retains(r, *i) || r.retains(l, *j))
                            }
                            (Target::Input(i), Target::Input(j)) => i == j,
                            _ => false,
                        };
                    (indirect, slot, x, y)
                })
                .min_by_key(|(indirect, ..)| *indirect)
            else {
                return status(Unchanged);
            };
            let (field, kind) = &a.fields[*slot];
            if indirect {
                path.push(match y {
                    Target::Input(k) => format!("input {k}"),
                    Target::Node(_) => r.label(y, kind),
                });
            }
            if (root || indirect)
                && let (Target::Node(i), Target::Node(j)) = (x, y)
            {
                root = false;
                a = &l.nodes[*i].body;
                b = &r.nodes[*j].body;
                continue;
            }
            break Difference {
                field: field.clone(),
                before: l.label(x, kind),
                after: r.label(y, kind),
            };
        };
        Change {
            status: if path.is_empty() {
                DirectlyChanged
            } else {
                TransitivelyAffected
            },
            path,
            difference: Some(difference),
        }
    }

    // Structural identity alone deliberately collapses identical recipes.
    // Check the correspondence of their occurrences separately. Traverse each
    // aligned pair only once, even for a diamond or many aliases of one root.
    fn sharing(&self) -> Vec<Difference> {
        let (l, r) = (self.left, self.right);
        let mut pending = vec![];
        for (key, a) in &l.exports {
            if let Some(b) = r.exports.get(key) {
                pending.push((key.clone(), a, b));
            }
        }
        if let Some((a, b)) = l.generator.as_ref().zip(r.generator.as_ref()) {
            pending.push(("generator".into(), a, b));
        }
        let mut seen = BTreeSet::new();
        let mut forwards = BTreeMap::new();
        let mut backwards = BTreeMap::new();
        let mut differences = Vec::new();
        while let Some((path, a, b)) = pending.pop() {
            if a.fields != b.fields {
                continue;
            }
            for ((slot, x), (_, y)) in a.links.iter().zip(&b.links) {
                let (Target::Node(i), Target::Node(j)) = (x, y) else {
                    continue;
                };
                if !seen.insert((*i, *j)) {
                    continue;
                }
                let at = format!("{path}.{}", a.fields[*slot].0);
                if l.identity(x) == r.identity(y) {
                    let (f, first) = forwards.entry(*i).or_insert((*j, at.clone()));
                    let (g, second) = backwards.entry(*j).or_insert((*i, at.clone()));
                    if *f != *j {
                        differences.push(Difference {
                            field: at.clone(),
                            before: format!("shared with {first}"),
                            after: "separate".into(),
                        });
                    }
                    if *g != *i {
                        differences.push(Difference {
                            field: at.clone(),
                            before: "separate".into(),
                            after: format!("shared with {second}"),
                        });
                    }
                }
                pending.push((at, &l.nodes[*i].body, &r.nodes[*j].body));
            }
        }
        differences
    }
}

pub fn diff(left: &Construction, right: &Construction) -> Report {
    let cmp = Comparison { left, right };
    let mut inputs = BTreeMap::new();
    for key in keys(&left.inputs, &right.inputs) {
        let (a, b) = (left.inputs.get(key), right.inputs.get(key));
        if a == b {
            continue;
        }
        let mut change = status(if a.is_none() {
            Added
        } else if b.is_none() {
            Removed
        } else {
            DirectlyChanged
        });
        change.difference = Some(Difference {
            field: "identity".into(),
            before: a.map(input_label).unwrap_or_default(),
            after: b.map(input_label).unwrap_or_default(),
        });
        inputs.insert(key.clone(), change);
    }
    let deferred = (left.frontier.is_some() || right.frontier.is_some()).then(|| Deferred {
        frontier: cmp.compare(left.frontier.as_ref(), right.frontier.as_ref(), false),
        generator: cmp.compare(left.generator.as_ref(), right.generator.as_ref(), false),
        exports: Unresolved,
    });
    let mut exports = BTreeMap::new();
    for key in keys(&left.exports, &right.exports) {
        let change = if deferred.is_some() {
            status(Unresolved)
        } else {
            cmp.compare(left.exports.get(key), right.exports.get(key), true)
        };
        exports.insert(key.clone(), change);
    }
    Report {
        inputs,
        exports,
        deferred,
        sharing: cmp.sharing(),
    }
}

impl fmt::Display for Difference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {}", self.field, self.before, self.after)
    }
}
impl fmt::Display for Change {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.status {
            Added => "added",
            Removed => "removed",
            DirectlyChanged => "directly changed",
            TransitivelyAffected => "transitively affected",
            Unchanged => "unchanged",
            Unresolved => "unresolved",
        })?;
        for step in &self.path {
            write!(f, " → {step}")?;
        }
        if let Some(d) = &self.difference {
            write!(f, " ({d})")?;
        }
        Ok(())
    }
}
impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (name, c) in &self.inputs {
            writeln!(f, "input {name}: {c}")?;
        }
        if let Some(d) = &self.deferred {
            writeln!(
                f,
                "frontier: {}\ngenerator: {}\nexports: unresolved until realization",
                d.frontier, d.generator
            )?;
        } else {
            writeln!(f, "exports:")?;
        }
        for (name, c) in &self.exports {
            writeln!(f, "  {name}: {c}")?;
        }
        for d in &self.sharing {
            writeln!(f, "sharing: {d}")?;
        }
        Ok(())
    }
}
