//! Compare two verified source graphs by following the same import aliases.
//! Instance IDs are local to a graph: they can change when a shorter route
//! appears, and equal digests do not imply shared declarations.
use super::{BTreeMap, BTreeSet, Graph, Serialize, VecDeque};
use serde_json::{Value, json};
use std::{collections::btree_map::Entry, fmt};

#[derive(Serialize)]
struct Change {
    route: String,
    field: &'static str,
    before: Value,
    after: Value,
}

// ID on one side -> ID on the other side -> one common route witnessing it.
type Sharing = BTreeMap<String, BTreeMap<String, String>>;

#[derive(Default, Serialize)]
pub struct Diff {
    changes: Vec<Change>,
    splits: Sharing,
    merges: Sharing,
}

impl Diff {
    fn compare<T: PartialEq + Serialize>(
        &mut self,
        route: &str,
        field: &'static str,
        a: &T,
        b: &T,
    ) {
        if a != b {
            self.changes.push(Change {
                route: route.into(),
                field,
                before: json!(a),
                after: json!(b),
            });
        }
    }
}

impl Graph {
    pub fn diff(&self, other: &Self) -> Diff {
        let mut report = Diff::default();
        report.compare("<root>", "name", &self.name, &other.name);
        report.compare(
            "<root>",
            "lock_version",
            &self.lock_version,
            &other.lock_version,
        );
        let mut queue = VecDeque::from([(String::new(), &self.dependencies, &other.dependencies)]);
        while let Some((prefix, left, right)) = queue.pop_front() {
            for alias in left.keys().chain(right.keys()).collect::<BTreeSet<_>>() {
                let route = if prefix.is_empty() {
                    alias.clone()
                } else {
                    format!("{prefix}:{alias}")
                };
                let (a, b) = (left.get(alias), right.get(alias));
                let (Some(a), Some(b)) = (a, b) else {
                    // No corresponding owner below an added or removed edge.
                    report.changes.push(Change {
                        route,
                        field: "dependency",
                        before: json!(a),
                        after: json!(b),
                    });
                    continue;
                };
                // Pins belong to the incoming edge, even on a repeated visit.
                report.compare(&route, "rev", &a.rev(), &b.rev());
                report.compare(&route, "store", &a.store(), &b.store());
                // Expand each *pair* once, not every path through a diamond
                // and not just the first pairing of either instance.
                let targets = report.splits.entry(a.id.clone()).or_default();
                let Entry::Vacant(pair) = targets.entry(b.id.clone()) else {
                    continue;
                };
                pair.insert(route.clone());
                report
                    .merges
                    .entry(b.id.clone())
                    .or_default()
                    .insert(a.id.clone(), route.clone());
                report.compare(&route, "id", &a.id, &b.id);
                let (a, b) = (&self.packages[&a.id], &other.packages[&b.id]);
                report.compare(&route, "name", &a.name, &b.name);
                report.compare(&route, "digest", &a.digest, &b.digest);
                report.compare(&route, "public", &a.public, &b.public);
                queue.push_back((route, &a.dependencies, &b.dependencies));
            }
        }
        report.splits.retain(|_, targets| targets.len() > 1);
        report.merges.retain(|_, sources| sources.len() > 1);
        report
    }
}

impl fmt::Display for Diff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.changes.is_empty() && self.splits.is_empty() && self.merges.is_empty() {
            return writeln!(f, "no source dependency changes");
        }
        for change in &self.changes {
            writeln!(
                f,
                "{} {}: {} → {}",
                change.route, change.field, change.before, change.after
            )?;
        }
        for (kind, groups) in [("split", &self.splits), ("merge", &self.merges)] {
            for (id, witnesses) in groups {
                writeln!(f, "{kind} {id}:")?;
                for (other, route) in witnesses {
                    writeln!(f, "  {other} via {route}")?;
                }
            }
        }
        Ok(())
    }
}
