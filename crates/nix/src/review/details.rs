//! Exhaustive known differences in the export-rooted construction DAG.
//! Producer pairs are visited once even when exports share many paths.
use super::{Construction, Fact, Recipe, Target, describe, keys};
use serde::Serialize;
use std::{collections::BTreeMap, fmt};

#[derive(Default, Serialize)]
pub struct Details {
    pub exports: BTreeMap<String, Vec<Edit>>,
    pub frontier: Vec<Edit>,
    pub generator: Vec<Edit>,
    pub producers: Vec<ProducerEdit>,
}

#[derive(Serialize)]
pub struct ProducerEdit {
    pub before: Option<Producer>,
    pub after: Option<Producer>,
    pub changes: Vec<Edit>,
}

#[derive(Serialize)]
pub struct Producer {
    pub name: String,
    pub identity: String,
}

#[derive(Serialize)]
pub struct Edit {
    pub field: String,
    pub occurrence: usize,
    pub before: Option<Atom>,
    pub after: Option<Atom>,
    /// Index into `Details.producers`, not a graph node number.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<usize>,
}

#[derive(Serialize, Eq, PartialEq, Ord, PartialOrd)]
#[serde(rename_all = "snake_case")]
pub enum Atom {
    Value(String),
    Literal(String),
    Reference {
        kind: String,
        label: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        input: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        producer: Option<String>,
    },
}

#[derive(Clone, Copy)]
struct Slot<'a> {
    fact: &'a Fact,
    target: Option<&'a Target>,
}
impl Slot<'_> {
    fn node(self) -> Option<usize> {
        match self.target {
            Some(Target::Node(i)) => Some(*i),
            _ => None,
        }
    }
    fn atom(self, side: &Construction) -> Atom {
        match self.fact {
            Fact::Value(s) => Atom::Value(s.clone()),
            Fact::Literal(s) => Atom::Literal(s.clone()),
            _ => Atom::Reference {
                kind: describe(self.fact),
                label: side.label(self.target.expect("reference slot"), self.fact),
                input: match self.target {
                    Some(Target::Input(k)) => Some(k.clone()),
                    _ => None,
                },
                producer: self.node().map(|i| side.nodes[i].id.clone()),
            },
        }
    }
}

fn slots(r: Option<&Recipe>, frontier: bool) -> BTreeMap<(&str, usize), Slot<'_>> {
    let mut result = BTreeMap::new();
    let Some(r) = r else { return result };
    let mut links = r.links.iter().peekable();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, (field, fact)) in r.fields.iter().enumerate() {
        let target = links.next_if(|(slot, _)| *slot == i).map(|(_, t)| t);
        let occurrence = counts.entry(field).or_default();
        result.insert(
            (field.as_str(), if frontier { i } else { *occurrence }),
            Slot { fact, target },
        );
        *occurrence += 1;
    }
    result
}

type Pair = (Option<usize>, Option<usize>);

pub(super) struct Work<'a> {
    left: &'a Construction,
    right: &'a Construction,
    indices: BTreeMap<Pair, usize>,
    queue: Vec<Pair>,
    forward: BTreeMap<usize, usize>,
    backward: BTreeMap<usize, usize>,
}

impl<'a> Work<'a> {
    pub(super) fn new(left: &'a Construction, right: &'a Construction) -> Self {
        Self {
            left,
            right,
            indices: BTreeMap::new(),
            queue: Vec::new(),
            forward: BTreeMap::new(),
            backward: BTreeMap::new(),
        }
    }

    // Keep the counterpart found at a matching site. Prefer an exact match
    // when a previously shared producer now has several variants.
    pub(super) fn align(&mut self, i: usize, j: usize) {
        if self.left.nodes[i].id == self.right.nodes[j].id {
            self.forward.insert(i, j);
            self.backward.insert(j, i);
        } else {
            self.forward.entry(i).or_insert(j);
            self.backward.entry(j).or_insert(i);
        }
    }

    fn cause(&mut self, pair: Pair, export: bool) -> Option<usize> {
        // Adding an alias is not adding the entire producer tree. Reuse the
        // comparison found through the other export, if any.
        let pair = match pair {
            (None, None) => return None,
            (None, Some(j)) if export => (self.backward.get(&j).copied(), Some(j)),
            (Some(i), None) if export => (Some(i), self.forward.get(&i).copied()),
            // Below roots, never jump sideways from a one-sided comparison
            // into an ancestor. The matched recipe is already covered.
            (None, Some(j)) if self.backward.contains_key(&j) => return None,
            (Some(i), None) if self.forward.contains_key(&i) => return None,
            pair => pair,
        };
        if let (Some(i), Some(j)) = pair
            && self.left.nodes[i].id == self.right.nodes[j].id
        {
            return None;
        }
        Some(*self.indices.entry(pair).or_insert_with(|| {
            self.queue.push(pair);
            self.queue.len() - 1
        }))
    }

    // Match by field and part, so adding an env key doesn't shift argv. The
    // frontier is a prefix encoding: preserve order across read kinds too.
    fn changes(&mut self, a: Option<&Recipe>, b: Option<&Recipe>, frontier: bool) -> Vec<Edit> {
        let mut before = slots(a, frontier);
        let after = slots(b, frontier);
        let mut edits = Vec::new();
        for (key, y) in after {
            let x = before.remove(&key);
            if x.is_some_and(|x| {
                x.fact == y.fact
                    && x.target.map(|t| self.left.identity(t))
                        == y.target.map(|t| self.right.identity(t))
            }) {
                continue;
            }
            edits.push((key, x, Some(y)));
        }
        edits.extend(before.into_iter().map(|(key, x)| (key, Some(x), None)));
        edits
            .into_iter()
            .map(|((field, occurrence), x, y)| Edit {
                field: field.into(),
                occurrence,
                before: x.map(|x| x.atom(self.left)),
                after: y.map(|y| y.atom(self.right)),
                cause: self.cause(
                    (x.and_then(Slot::node), y.and_then(Slot::node)),
                    field == "export",
                ),
            })
            .collect()
    }

    pub(super) fn finish(mut self) -> Details {
        let (left, right) = (self.left, self.right);
        let mut details = Details::default();
        if left.frontier.is_some() || right.frontier.is_some() {
            details.frontier = self.changes(left.frontier.as_ref(), right.frontier.as_ref(), true);
            details.generator =
                self.changes(left.generator.as_ref(), right.generator.as_ref(), false);
        } else {
            for key in keys(&left.exports, &right.exports) {
                let changes = self.changes(left.exports.get(key), right.exports.get(key), false);
                if !changes.is_empty() {
                    details.exports.insert(key.clone(), changes);
                }
            }
        }
        while let Some(&(i, j)) = self.queue.get(details.producers.len()) {
            let a = i.map(|i| &left.nodes[i]);
            let b = j.map(|j| &right.nodes[j]);
            let changes = self.changes(a.map(|p| &p.body), b.map(|p| &p.body), false);
            details.producers.push(ProducerEdit {
                before: a.map(|p| Producer {
                    name: p.name.clone(),
                    identity: p.id.clone(),
                }),
                after: b.map(|p| Producer {
                    name: p.name.clone(),
                    identity: p.id.clone(),
                }),
                changes,
            });
        }
        details
    }
}

fn show(atom: &Option<Atom>) -> String {
    match atom {
        None => "(absent)".into(),
        Some(Atom::Value(s)) => s.clone(),
        Some(Atom::Literal(s)) => format!("{s:?}"),
        Some(Atom::Reference {
            kind,
            label,
            producer: Some(id),
            ..
        }) => format!("{kind} {label} [{}]", &id[..12]),
        Some(Atom::Reference {
            kind,
            label,
            producer: None,
            ..
        }) => format!("{kind} {label}"),
    }
}
impl fmt::Display for Details {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn list(f: &mut fmt::Formatter<'_>, label: &str, edits: &[Edit]) -> fmt::Result {
            if edits.is_empty() {
                return Ok(());
            }
            writeln!(f, "{label}:")?;
            // Workspace references often occur again in the lowered argv.
            // Group identical changes in prose only; JSON keeps every site.
            let mut groups = BTreeMap::new();
            for edit in edits {
                let key = (&edit.before, &edit.after, edit.cause);
                groups.entry(key).or_insert_with(Vec::new).push(edit);
            }
            for sites in groups.values() {
                let edit = sites
                    .iter()
                    .find(|e| e.field.starts_with("workspace["))
                    .copied()
                    .unwrap_or(sites[0]);
                write!(f, "  {}", edit.field)?;
                if edit.occurrence > 0 {
                    write!(f, "[part {}]", edit.occurrence)?;
                }
                if sites.len() > 1 {
                    write!(f, " (+{} other sites)", sites.len() - 1)?;
                }
                write!(f, ": {} → {}", show(&edit.before), show(&edit.after))?;
                if let Some(i) = edit.cause {
                    write!(f, " (see producer change {i})")?;
                }
                writeln!(f)?;
            }
            Ok(())
        }
        for (key, edits) in &self.exports {
            list(f, &format!("export {key}"), edits)?;
        }
        list(f, "frontier", &self.frontier)?;
        list(f, "generator", &self.generator)?;
        for (i, producer) in self.producers.iter().enumerate() {
            let name = |p: &Option<Producer>| {
                p.as_ref()
                    .map(|p| format!("{} [{}]", p.name, &p.identity[..12]))
                    .unwrap_or_else(|| "(absent)".into())
            };
            list(
                f,
                &format!(
                    "producer change {i}: {} → {}",
                    name(&producer.before),
                    name(&producer.after)
                ),
                &producer.changes,
            )?;
        }
        Ok(())
    }
}
