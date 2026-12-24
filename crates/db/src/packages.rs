//! Source package discovery happens before creating a workspace. Only the
//! explicit CLI sync command supplies a fetcher; linking never runs Git.
use crate::Libraries;
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const FILE: &str = "naktam.json";

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    source: Option<PathBuf>,
    #[serde(default)]
    dependencies: Vec<Dependency>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Dependency {
    Local {
        name: String,
        path: PathBuf,
    },
    Git {
        name: String,
        git: String,
        rev: String,
    },
}

fn manifest(dir: &Path) -> Result<Manifest> {
    let path = dir.join(FILE);
    if !path.try_exists()? {
        return Ok(Manifest::default()); // plain source trees are packages too
    }
    let bytes = fs::read(&path).with_context(|| format!("cannot read {}", path.display()))?;
    serde_json::from_slice(&bytes).with_context(|| format!("invalid {}", path.display()))
}

/// Find the closest package to an entry, independent of the working directory.
pub fn discover(dir: &Path) -> Result<Option<PathBuf>> {
    for parent in dir.canonicalize()?.ancestors() {
        if parent.join(FILE).try_exists()? {
            return Ok(Some(parent.to_owned()));
        }
        if parent.join(".git").try_exists()? {
            break;
        }
    }
    Ok(None)
}

pub type Fetch = fn(url: &str, rev: &str, dest: &Path) -> Result<()>;

/// All imports currently share one namespace. Reject conflicting requirements
/// rather than letting traversal order choose a version. CLI roots are explicit
/// replacements, just like using --library without a manifest.
pub fn resolve(
    dir: &Path,
    libraries: &mut Libraries,
    fetch: Option<Fetch>,
) -> Result<BTreeMap<String, PathBuf>> {
    let root = dir.canonicalize()?;
    let mut resolver = Resolver {
        cache: root.join(".naktam/deps"),
        overrides: libraries.names().map(str::to_owned).collect(),
        libraries,
        fetch,
        roots: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    resolver.visit(&root, None, false)?;
    Ok(resolver.roots)
}

struct Resolver<'a> {
    cache: PathBuf,
    libraries: &'a mut Libraries,
    overrides: BTreeSet<String>,
    roots: BTreeMap<String, PathBuf>,
    visiting: BTreeSet<PathBuf>,
    fetch: Option<Fetch>,
}

impl Resolver<'_> {
    fn visit(&mut self, dir: &Path, prefix: Option<&str>, fetched: bool) -> Result<()> {
        ensure!(
            self.visiting.len() < 128 && self.visiting.insert(dir.to_owned()),
            "cyclic or excessively deep package dependency at {}",
            dir.display()
        );
        let package = manifest(dir)?;
        let source = package.source.as_deref().unwrap_or(Path::new("."));
        ensure!(
            !source.is_absolute() && !source.as_os_str().is_empty(),
            "expected a relative source directory"
        );
        let source = dir
            .join(source)
            .canonicalize()
            .with_context(|| format!("cannot resolve source {}", dir.join(source).display()))?;
        ensure!(
            source.starts_with(dir) && source.is_dir(),
            "source must be a directory inside {}",
            dir.display()
        );
        if let Some(name) = prefix {
            if let Some(existing) = self.roots.get(name) {
                ensure!(
                    *existing == source,
                    "conflicting package `{name}`: {} and {}",
                    existing.display(),
                    source.display()
                );
                self.visiting.remove(dir);
                return Ok(());
            }
            self.libraries.add(name, &source)?;
            self.roots.insert(name.to_owned(), source);
        }
        let mut names = BTreeSet::new();
        for dep in package.dependencies {
            let name = match &dep {
                Dependency::Local { name, .. } | Dependency::Git { name, .. } => name,
            };
            Libraries::validate_name(name)?;
            ensure!(
                names.insert(name.clone()),
                "duplicate package `{name}` in {}",
                dir.display()
            );
            if self.overrides.contains(name) {
                continue;
            }
            let (child, git) = match &dep {
                Dependency::Local { path, .. } => {
                    ensure!(!fetched, "Git package cannot depend on local path `{name}`");
                    ensure!(
                        !path.as_os_str().is_empty() && path.is_relative(),
                        "expected a relative path for `{name}`"
                    );
                    (dir.join(path), false)
                }
                Dependency::Git { git, rev, .. } => {
                    ensure!(
                        rev.len() == 40
                            && rev
                                .bytes()
                                .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()),
                        "package `{name}` needs a full lowercase Git commit ID"
                    );
                    ensure!(
                        git.starts_with("https://") || (!fetched && git.starts_with("file:///")),
                        "unsupported Git URL for `{name}`"
                    );
                    let dest = self.cache.join(rev);
                    if !dest.try_exists()? {
                        let fetch = self.fetch.with_context(|| {
                            format!("missing `{name}` at {rev}; run `naktam sync`")
                        })?;
                        fetch(git, rev, &dest)?;
                    }
                    (dest, true)
                }
            };
            let child = child
                .canonicalize()
                .with_context(|| format!("cannot resolve `{name}` at {}", child.display()))?;
            self.visit(&child, Some(name), git)
                .with_context(|| format!("package `{name}` required by {}", dir.display()))?;
        }
        self.visiting.remove(dir);
        Ok(())
    }
}
