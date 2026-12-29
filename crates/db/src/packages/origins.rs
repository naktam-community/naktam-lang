//! A diagnostic view of the resolved graph. No file paths, repository URLs
//! or new lookups: a checked pin preview may never have existed on disk.
use naktam_core::{Diagnostic, ItemKind, Program};
use std::{collections::BTreeMap, fmt::Write, sync::Arc};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Origins(Arc<BTreeMap<String, Origin>>);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Origin {
    package: String,
    owner: String,
    alias: String,
    rev: Option<String>,
    workspace: bool,
}

impl Origins {
    // Record the actual discovery edge. A flat lock or an override can make
    // the linked namespace differ from the surviving route to the package.
    pub(super) fn record(
        &mut self,
        id: &str,
        package: &str,
        owner: &str,
        alias: &str,
        rev: Option<&str>,
    ) {
        Arc::make_mut(&mut self.0).insert(
            id.into(),
            Origin {
                package: package.into(),
                owner: owner.into(),
                alias: alias.into(),
                rev: rev.map(str::to_owned),
                workspace: false,
            },
        );
    }

    pub(super) fn mark_workspace(&mut self, id: &str) {
        Arc::make_mut(&mut self.0)
            .get_mut(id)
            .expect("resolved replacement")
            .workspace = true;
    }

    fn describe(&self, origin: &Origin) -> String {
        let mut chain = vec![origin];
        while let Some(parent) = self.0.get(&chain.last().unwrap().owner) {
            chain.push(parent);
        }
        chain.reverse();
        let route = chain
            .iter()
            .map(|edge| edge.alias.as_str())
            .collect::<Vec<_>>()
            .join(":");
        let source = if origin.workspace {
            "workspace replacement".to_owned()
        } else if let Some(rev) = &origin.rev {
            format!("Git {rev}")
        } else if let Some((i, rev)) = chain
            .iter()
            .enumerate()
            .rev()
            .take_while(|(_, edge)| !edge.workspace)
            .find_map(|(i, edge)| Some((i, edge.rev.as_ref()?)))
        {
            // A path below a fetched package is bundled in that pin. Never
            // attribute its parent's revision to the child as a direct pin.
            let owner = chain[..=i]
                .iter()
                .map(|edge| edge.alias.as_str())
                .collect::<Vec<_>>()
                .join(":");
            format!("bundled with `{owner}` at Git {rev}")
        } else {
            "local path".to_owned()
        };
        format!("`{route}` ({source})")
    }

    fn split<'a>(&self, expected: &'a str, found: &str) -> Option<(&'a str, &Origin, &Origin)> {
        let (left, name) = expected.split_once('.')?;
        let (right, other) = found.split_once('.')?;
        if left == right || name != other {
            return None;
        }
        let (a, b) = (self.0.get(left)?, self.0.get(right)?);
        (a.package == b.package).then_some((name, a, b))
    }

    pub(crate) fn explain(&self, program: &Program, error: &mut Diagnostic) {
        // Dictionary search distinguishes declared record interfaces too,
        // even when their underlying fields are structurally identical.
        let dictionary = error.missing_dictionaries.iter().find_map(|missing| {
            missing.candidates.iter().find_map(|(head, candidate)| {
                Some((self.split(&missing.expected, head)?, candidate))
            })
        });
        let (name, a, b) = if let Some(((name, a, b), candidate)) = dictionary {
            let _ = write!(
                error.message,
                "\n`{candidate}` provides a different instance of `{name}`."
            );
            (name, a, b)
        } else {
            let Some([expected, found]) = error.conflicting_globals.as_deref() else {
                return;
            };
            let Some(split) = self.split(expected, found) else {
                return;
            };
            // Differing values of an index aren't split type declarations.
            if ![expected, found].iter().all(|head| {
                program
                    .items
                    .iter()
                    .any(|item| matches!(&item.kind, ItemKind::Data(n, ..) if n == *head))
            }) {
                return;
            }
            split
        };
        let _ = write!(
            error.message,
            "\nPackage split: `{name}` comes from two instances of `{}`.\n  expected via {}\n  found via {}\nUse the same Git pin or local checkout on both routes. Inspect `naktam package graph --json`.",
            a.package,
            self.describe(a),
            self.describe(b)
        );
    }
}
