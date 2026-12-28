//! Explain a source dependency by retaining exactly the edges on routes to it.
use super::{BTreeMap, BTreeSet, Edge, Graph, Serialize, VecDeque};
use anyhow::{Context, Result};
use std::fmt;

#[derive(Serialize)]
pub struct Trace<'a> {
    id: &'a str,
    name: &'a str,
    digest: &'a str,
    other_instances: Vec<&'a str>,
    edges: Vec<Step<'a>>,
}

#[derive(Serialize)]
struct Step<'a> {
    // None denotes the consumer, which has no instance ID.
    owner: Option<&'a str>,
    alias: &'a str,
    #[serde(flatten)]
    edge: &'a Edge,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    workspace: bool,
}

impl Graph {
    pub fn why(&self, route: &str) -> Result<Trace<'_>> {
        // In a flat lock an ID doesn't have to be a route from the consumer.
        let (id, target) = self
            .packages
            .get_key_value(route)
            .or_else(|| self.packages.get_key_value(&self.follow(route)?.id))
            .with_context(|| {
                format!("unknown package route `{route}`; inspect `naktam package graph --json`")
            })?;

        // Mark ancestors before walking from the consumer. Shared suffixes
        // contribute only one set of edges, even with exponentially many paths.
        let mut parents = BTreeMap::<&str, Vec<&str>>::new();
        for (owner, package) in &self.packages {
            for edge in package.dependencies.values() {
                parents.entry(&edge.id).or_default().push(owner);
            }
        }
        let mut needed = BTreeSet::new();
        let mut stack = vec![id.as_str()];
        while let Some(child) = stack.pop() {
            if needed.insert(child)
                && let Some(owners) = parents.remove(child)
            {
                stack.extend(owners);
            }
        }
        let mut edges = Vec::new();
        let mut expanded = BTreeSet::new();
        let mut queue = VecDeque::from([(None, &self.dependencies)]);
        while let Some((owner, dependencies)) = queue.pop_front() {
            for (alias, edge) in dependencies {
                let child = edge.id.as_str();
                if !needed.contains(child) {
                    continue;
                }
                edges.push(Step {
                    owner,
                    alias,
                    edge,
                    workspace: self.replacements.contains(child),
                });
                if expanded.insert(child) {
                    queue.push_back((Some(child), &self.packages[child].dependencies));
                }
            }
        }
        Ok(Trace {
            id,
            name: &target.name,
            digest: &target.digest,
            other_instances: self
                .packages
                .iter()
                .filter(|(key, package)| *key != id && package.name == target.name)
                .map(|(key, _)| key.as_str())
                .collect(),
            edges,
        })
    }
}

impl fmt::Display for Trace<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{} ({})", self.id, self.name)?;
        for step in &self.edges {
            let route = match step.owner {
                Some(owner) => format!("{owner}:{}", step.alias),
                None => step.alias.to_owned(),
            };
            write!(f, "  {route}")?;
            if route != step.edge.id {
                write!(f, " → {}", step.edge.id)?;
            }
            if step.workspace {
                writeln!(f, " (workspace replacement)")?;
            } else if let Some(rev) = &step.edge.rev {
                writeln!(f, " (Git {rev})")?;
            } else {
                writeln!(f, " (path)")?;
            }
        }
        if !self.other_instances.is_empty() {
            writeln!(
                f,
                "also named {}: {}",
                self.name,
                self.other_instances.join(", ")
            )?;
        }
        Ok(())
    }
}
