//! Compare the checked choices, not the definitions' bodies, source positions
//! or build results. Each side has its own source map and package namespace.
use super::{Choice, Report, Selection};
use serde::Serialize;
use std::{
    collections::{BTreeMap, VecDeque},
    fmt,
};

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Added,
    Removed,
    Changed,
    PrerequisitesChanged,
    Unchanged,
}

#[derive(Serialize)]
struct Change<'a> {
    status: Status,
    before: Option<&'a Selection>,
    after: Option<&'a Selection>,
    prerequisites: Vec<Change<'a>>,
}

impl<'a> Change<'a> {
    fn compare(left: Option<&'a Choice>, right: Option<&'a Choice>) -> Self {
        // Children are arguments of the selected dictionary. Their order
        // matters, even for two requirements with the same interface.
        let a = left.map_or(&[][..], |c| c.prerequisites.as_slice());
        let b = right.map_or(&[][..], |c| c.prerequisites.as_slice());
        let prerequisites: Vec<_> = (0..a.len().max(b.len()))
            .map(|i| Self::compare(a.get(i), b.get(i)))
            .collect();
        let before = left.map(|c| &c.selection);
        let after = right.map(|c| &c.selection);
        let status = match (before, after) {
            (None, _) => Status::Added,
            (_, None) => Status::Removed,
            (Some(l), Some(r))
                if l.goal != r.goal || l.provider != r.provider || l.scope != r.scope =>
            {
                Status::Changed
            }
            _ if prerequisites
                .iter()
                .any(|child| child.status != Status::Unchanged) =>
            {
                Status::PrerequisitesChanged
            }
            _ => Status::Unchanged,
        };
        Self {
            status,
            before,
            after,
            prerequisites,
        }
    }

    fn render(&self, f: &mut fmt::Formatter<'_>, indent: usize) -> fmt::Result {
        write!(f, "{:indent$}", "")?;
        match (self.before, self.after) {
            (Some(l), Some(r)) if l.goal != r.goal => writeln!(f, "{l} → {r}")?,
            (Some(l), Some(r)) if self.status == Status::Changed => {
                writeln!(f, "{l} → {} [{}]", r.provider, r.scope)?;
            }
            (Some(l), Some(_)) if self.status == Status::PrerequisitesChanged => {
                writeln!(f, "{l} (prerequisites changed)")?;
            }
            (Some(l), Some(_)) => writeln!(f, "{l} (unchanged)")?,
            (Some(l), None) => writeln!(f, "- {l}")?,
            (None, Some(r)) => writeln!(f, "+ {r}")?,
            (None, None) => unreachable!(),
        }
        if self.status != Status::Unchanged {
            for child in &self.prerequisites {
                child.render(f, indent + 2)?;
            }
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct Root<'a> {
    declaration: &'a str,
    #[serde(flatten)]
    change: Change<'a>,
}

#[derive(Serialize)]
#[serde(transparent)]
pub(crate) struct Changes<'a>(Vec<Root<'a>>);

impl Report {
    pub(crate) fn compare<'a>(&'a self, other: &'a Self) -> Changes<'a> {
        // Entry filenames and line numbers often change between targets.
        // Match each occurrence once, in source order within its declaration
        // and goal. An unrelated request cannot shift later matches.
        let mut remaining = BTreeMap::<_, VecDeque<usize>>::new();
        for (i, r) in other.resolutions.iter().enumerate() {
            remaining
                .entry((&r.declaration, &r.choice.selection.goal))
                .or_default()
                .push_back(i);
        }
        let mut matched = vec![false; other.resolutions.len()];
        let mut roots = Vec::new();
        for l in &self.resolutions {
            let right = remaining
                .get_mut(&(&l.declaration, &l.choice.selection.goal))
                .and_then(VecDeque::pop_front)
                .map(|i| {
                    matched[i] = true;
                    &other.resolutions[i].choice
                });
            roots.push(Root {
                declaration: &l.declaration,
                change: Change::compare(Some(&l.choice), right),
            });
        }
        for (r, used) in other.resolutions.iter().zip(matched) {
            if !used {
                roots.push(Root {
                    declaration: &r.declaration,
                    change: Change::compare(None, Some(&r.choice)),
                });
            }
        }
        Changes(roots)
    }
}

impl fmt::Display for Changes<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self
            .0
            .iter()
            .all(|root| root.change.status == Status::Unchanged)
        {
            return writeln!(f, "resolutions: unchanged");
        }
        writeln!(f, "resolutions:")?;
        for root in &self.0 {
            let change = &root.change;
            if change.status == Status::Unchanged {
                continue;
            }
            write!(f, "  {}", root.declaration)?;
            let before = change.before.and_then(|s| s.at.as_ref());
            if let Some(at) = before {
                write!(f, " {at}")?;
            }
            if let Some(at) = change.after.and_then(|s| s.at.as_ref()) {
                if before.is_some() {
                    write!(f, " →")?;
                }
                write!(f, " {at}")?;
            }
            writeln!(f)?;
            change.render(f, 4)?;
        }
        Ok(())
    }
}
