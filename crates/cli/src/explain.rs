//! Project successful dictionary searches onto logical source locations.
//! `explain` and `diff --resolutions` share this projection; neither needs
//! a second search or a parser for diagnostic text.
mod comparison;
use anyhow::{Context, Result};
pub(super) use comparison::Changes;
use naktam_db::{Bundle, Libraries};
use naktam_verify::{DictionaryScope, Resolution, ResolutionSite};
use serde::Serialize;
use std::{fmt, ops::Range};

#[derive(Serialize)]
struct Location {
    file: String,
    line: usize,
    column: usize,
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.column)
    }
}

#[derive(Serialize)]
struct Selection {
    #[serde(skip_serializing_if = "Option::is_none")]
    at: Option<Location>,
    goal: String,
    provider: String,
    scope: &'static str,
    definition: Option<Location>,
}

impl fmt::Display for Selection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} via {} [{}]", self.goal, self.provider, self.scope)
    }
}

#[derive(Serialize)]
struct Choice {
    #[serde(flatten)]
    selection: Selection,
    prerequisites: Vec<Choice>,
}

impl Choice {
    fn new(
        resolution: Resolution,
        at: Option<Location>,
        locate: &impl Fn(&Range<usize>) -> Result<Location>,
    ) -> Result<Self> {
        let provider = resolution.provider;
        Ok(Self {
            selection: Selection {
                at,
                goal: resolution.goal,
                provider: provider.name,
                scope: match provider.scope {
                    DictionaryScope::Constructor => "constructor",
                    DictionaryScope::Prelude => "prelude",
                    DictionaryScope::Import => "import",
                    DictionaryScope::Module => "module",
                    DictionaryScope::Local(_) => "local",
                },
                definition: provider.definition.as_ref().map(locate).transpose()?,
            },
            prerequisites: provider
                .prerequisites
                .into_iter()
                .map(|child| Self::new(child, None, locate))
                .collect::<Result<_>>()?,
        })
    }

    fn print(&self, indent: usize) {
        if let Some(at) = &self.selection.at {
            println!("{at}");
        }
        print!("{:indent$}{}", "", self.selection);
        if let Some(location) = &self.selection.definition {
            print!(" ({location})");
        }
        println!();
        for child in &self.prerequisites {
            child.print(indent + 2);
        }
    }
}

#[derive(Serialize)]
struct Request {
    #[serde(skip)]
    declaration: String,
    #[serde(flatten)]
    choice: Choice,
}

#[derive(Default, Serialize)]
pub(super) struct Report {
    resolutions: Vec<Request>,
}

impl Report {
    pub(super) fn collect(
        bundle: &Bundle,
        libraries: &Libraries,
        mut sites: Vec<ResolutionSite>,
        all: bool,
    ) -> Result<Self> {
        let entry = &bundle.files[0];
        let locate = |span: &Range<usize>| -> Result<Location> {
            let (unit, local) = bundle.locate(span);
            let file = libraries
                .source_name(&entry.path, &unit.path)
                .with_context(|| format!("cannot identify source {}", unit.path))?;
            let prefix = &unit.text[..local.start];
            Ok(Location {
                file,
                line: prefix.bytes().filter(|&b| b == b'\n').count() + 1,
                column: prefix.rsplit('\n').next().unwrap().chars().count() + 1,
            })
        };
        // Inference may need to solve a later indexed request first. Source
        // order is more useful here; keep all requests at the same position.
        sites.retain(|site| all || site.span.start <= entry.text.len());
        sites.sort_by_key(|site| site.span.start);
        let resolutions = sites
            .into_iter()
            .map(|site| {
                Ok(Request {
                    declaration: site.declaration,
                    choice: Choice::new(site.resolution, Some(locate(&site.span)?), &locate)?,
                })
            })
            .collect::<Result<_>>()?;
        Ok(Self { resolutions })
    }

    pub(super) fn show(&self, json: bool) -> Result<()> {
        if json {
            println!("{}", serde_json::to_string_pretty(self)?);
        } else if self.resolutions.is_empty() {
            println!("No automatic dictionary selections.");
        } else {
            for root in &self.resolutions {
                root.choice.print(2);
            }
        }
        Ok(())
    }
}
