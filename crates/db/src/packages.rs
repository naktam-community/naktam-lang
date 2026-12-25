//! Source package discovery and resolution.
//!
//! Package resolution is deliberately split from linking. This module is the
//! only place that reads package manifests, package locks, or a dependency
//! checkout. The compiler receives the resulting source roots through
//! [`Libraries`] and remains filesystem-independent after that boundary.
use crate::Libraries;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub const MANIFEST_FILE: &str = "naktam.toml";
pub const LOCK_FILE: &str = "naktam.package.lock";
const LOCK_VERSION: u32 = 1;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub package: Package,
    #[serde(default)]
    pub targets: BTreeMap<String, String>,
    #[serde(default)]
    pub dependencies: BTreeMap<String, Dependency>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Package {
    pub name: String,
    #[serde(default = "default_source")]
    pub source: PathBuf,
    #[serde(default)]
    pub public: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Dependency {
    pub path: Option<PathBuf>,
    pub git: Option<String>,
    pub rev: Option<String>,
    #[serde(default)]
    pub builtin: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LockFile {
    version: u32,
    packages: BTreeMap<String, LockedPackage>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LockedPackage {
    digest: String,
    public: Vec<String>,
}

fn default_source() -> PathBuf {
    PathBuf::from("src")
}

pub fn read_manifest(dir: &Path) -> Result<Manifest> {
    let path = dir.join(MANIFEST_FILE);
    let bytes = fs::read(&path).with_context(|| format!("cannot read {}", path.display()))?;
    toml::from_str(std::str::from_utf8(&bytes).context("manifest is not UTF-8")?)
        .with_context(|| format!("invalid {}", path.display()))
}

/// Find the closest package to an entry, independent of the working directory.
pub fn discover(dir: &Path) -> Result<Option<PathBuf>> {
    for parent in dir.canonicalize()?.ancestors() {
        if parent.join(MANIFEST_FILE).try_exists()? {
            return Ok(Some(parent.to_owned()));
        }
        if parent.join(".git").try_exists()? {
            break;
        }
    }
    Ok(None)
}

pub type Fetch = fn(url: &str, rev: &str, dest: &Path) -> Result<()>;

/// Resolve the package graph. With no fetcher this is an offline operation and
/// requires a matching package lock whenever the manifest has dependencies.
/// Supplying a fetcher is reserved for explicit package resolve/update commands
/// and atomically refreshes the package lock.
pub fn resolve(
    dir: &Path,
    libraries: &mut Libraries,
    fetch: Option<Fetch>,
) -> Result<BTreeMap<String, PathBuf>> {
    let root = dir.canonicalize()?;
    let package = read_manifest(&root)?;
    Libraries::validate_name(&package.package.name)?;
    let lock_path = root.join(LOCK_FILE);
    let locked = if fetch.is_none() && lock_path.try_exists()? {
        let bytes =
            fs::read(&lock_path).with_context(|| format!("cannot read {}", lock_path.display()))?;
        let lock: LockFile =
            toml::from_str(std::str::from_utf8(&bytes).context("package lock is not UTF-8")?)
                .with_context(|| format!("invalid {}", lock_path.display()))?;
        ensure!(
            lock.version == LOCK_VERSION,
            "unsupported package lock version {}",
            lock.version
        );
        Some(lock.packages)
    } else {
        None
    };
    if fetch.is_none() && !package.dependencies.is_empty() && locked.is_none() {
        anyhow::bail!(
            "missing {}; run `naktam package resolve`",
            lock_path.display()
        );
    }
    let overrides = libraries.names().map(str::to_owned).collect();
    let mut resolver = Resolver {
        root: root.clone(),
        cache: root.join(".naktam/deps"),
        libraries,
        overrides,
        fetch,
        locked,
        resolved: BTreeMap::new(),
        roots: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    resolver.visit(&root, None, false)?;
    if fetch.is_some() {
        write_lock(&lock_path, &resolver.resolved)?;
    }
    Ok(resolver.roots)
}

/// Resolve a named target from a package manifest.
pub fn target(dir: &Path, name: &str) -> Result<PathBuf> {
    let root = dir.canonicalize()?;
    let manifest = read_manifest(&root)?;
    let file = manifest
        .targets
        .get(name)
        .with_context(|| format!("unknown package target `{name}`"))?;
    ensure!(
        !manifest.package.source.is_absolute(),
        "package source must be relative"
    );
    let source = root.join(&manifest.package.source).canonicalize()?;
    ensure!(
        source.starts_with(&root) && source.is_dir(),
        "package source must be a directory inside the package"
    );
    let path = source.join(file);
    ensure!(
        file.ends_with(".nk"),
        "target `{name}` must name a .nk file"
    );
    let path = path
        .canonicalize()
        .with_context(|| format!("cannot resolve target `{name}`"))?;
    ensure!(
        path.starts_with(&source) && path.is_file(),
        "target `{name}` is outside the package source"
    );
    Ok(path)
}

fn write_lock(path: &Path, packages: &BTreeMap<String, LockedPackage>) -> Result<()> {
    let lock = LockFile {
        version: LOCK_VERSION,
        packages: packages.clone(),
    };
    let text = toml::to_string_pretty(&lock)?;
    let tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap_or(Path::new(".")))?;
    fs::write(tmp.path(), text.as_bytes())?;
    tmp.persist(path)
        .with_context(|| format!("cannot replace {}", path.display()))?;
    Ok(())
}

struct Resolver<'a> {
    root: PathBuf,
    cache: PathBuf,
    libraries: &'a mut Libraries,
    overrides: BTreeSet<String>,
    fetch: Option<Fetch>,
    locked: Option<BTreeMap<String, LockedPackage>>,
    resolved: BTreeMap<String, LockedPackage>,
    roots: BTreeMap<String, PathBuf>,
    visiting: BTreeSet<PathBuf>,
}

impl Resolver<'_> {
    fn visit(&mut self, dir: &Path, prefix: Option<&str>, fetched: bool) -> Result<()> {
        ensure!(
            self.visiting.len() < 128 && self.visiting.insert(dir.to_owned()),
            "cyclic or excessively deep package dependency at {}",
            dir.display()
        );
        let package = read_manifest(dir)?;
        Libraries::validate_name(&package.package.name)?;
        let source = dir
            .join(&package.package.source)
            .canonicalize()
            .with_context(|| {
                format!(
                    "cannot resolve source {}",
                    dir.join(&package.package.source).display()
                )
            })?;
        ensure!(
            source.starts_with(dir) && source.is_dir(),
            "source must be a directory inside {}",
            dir.display()
        );
        let digest = source_digest(&source)?;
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
            if let Some(existing) = self.libraries.root_path(name) {
                ensure!(
                    Path::new(existing).canonicalize()? == source,
                    "conflicting package `{name}`: {} and {}",
                    existing,
                    source.display()
                );
                self.roots.insert(name.to_owned(), source.clone());
                self.visiting.remove(dir);
                return Ok(());
            }
            if let Some(lock) = &self.locked {
                let entry = lock.get(name).with_context(|| {
                    format!(
                        "package `{name}` is not present in {}",
                        self.root.join(LOCK_FILE).display()
                    )
                })?;
                ensure!(
                    entry.digest == digest,
                    "package `{name}` source changed; run `naktam package resolve`"
                );
                ensure!(
                    entry.public == package.package.public,
                    "package `{name}` public module list changed; run `naktam package resolve`"
                );
            }
            self.libraries
                .add_package(name, &source, &package.package.public, &digest)?;
            self.roots.insert(name.to_owned(), source.clone());
            self.resolved.insert(
                name.to_owned(),
                LockedPackage {
                    digest,
                    public: package.package.public.clone(),
                },
            );
        }
        let mut names = BTreeSet::new();
        for (name, dependency) in package.dependencies {
            ensure!(
                names.insert(name.clone()),
                "duplicate package `{name}` in {}",
                dir.display()
            );
            if dependency.builtin {
                ensure!(name == "Std", "only Std may be a builtin package");
                continue;
            }
            Libraries::validate_name(name.as_str())?;
            if self.overrides.contains(&name) {
                continue;
            }
            let (child, child_fetched) = self.child(dir, &name, &dependency, fetched)?;
            let child = child
                .canonicalize()
                .with_context(|| format!("cannot resolve `{name}`"))?;
            self.visit(&child, Some(&name), child_fetched)
                .with_context(|| format!("package `{name}` required by {}", dir.display()))?;
        }
        self.visiting.remove(dir);
        Ok(())
    }

    fn child(
        &self,
        dir: &Path,
        name: &str,
        dependency: &Dependency,
        fetched: bool,
    ) -> Result<(PathBuf, bool)> {
        match (&dependency.path, &dependency.git, &dependency.rev) {
            (Some(path), None, None) => {
                ensure!(!fetched, "Git package cannot depend on local path `{name}`");
                ensure!(
                    path.is_relative() && !path.as_os_str().is_empty(),
                    "expected a relative path for `{name}`"
                );
                Ok((dir.join(path), false))
            }
            (None, Some(url), Some(rev)) => {
                ensure!(
                    rev.len() == 40
                        && rev
                            .bytes()
                            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()),
                    "package `{name}` needs a full lowercase Git commit ID"
                );
                ensure!(
                    url.starts_with("https://") || (!fetched && url.starts_with("file:///")),
                    "unsupported Git URL for `{name}`"
                );
                let dest = self.cache.join(rev);
                if !dest.try_exists()? {
                    let fetch = self
                        .fetch
                        .with_context(|| format!("missing `{name}` at {rev}; run `naktam sync`"))?;
                    fetch(url, rev, &dest)?;
                }
                Ok((dest, true))
            }
            _ => {
                anyhow::bail!("dependency `{name}` must specify exactly one path or git/rev source")
            }
        }
    }
}

pub fn source_digest(root: &Path) -> Result<String> {
    let mut files = Vec::new();
    collect_files(root, root, &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hash = Sha256::new();
    for (relative, path) in files {
        let bytes = fs::read(&path).with_context(|| format!("cannot read {}", path.display()))?;
        hash.update(relative.as_bytes());
        hash.update([0]);
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes);
    }
    Ok(format!("{:x}", hash.finalize()))
}

fn collect_files(root: &Path, dir: &Path, files: &mut Vec<(String, PathBuf)>) -> Result<()> {
    for entry in fs::read_dir(dir).with_context(|| format!("cannot read {}", dir.display()))? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        if name == ".git" || name == ".naktam" {
            continue;
        }
        if path.is_dir() {
            collect_files(root, &path, files)?;
        } else if path.is_file() {
            let relative = path
                .strip_prefix(root)
                .unwrap()
                .to_string_lossy()
                .replace(std::path::MAIN_SEPARATOR, "/");
            files.push((relative, path));
        }
    }
    Ok(())
}
