//! Source package discovery and resolution.
//!
//! Package resolution is deliberately split from linking. This module is the
//! only place that reads package manifests, package locks, or a dependency
//! checkout. The compiler receives the resulting source roots through
//! [`Libraries`] and remains filesystem-independent after that boundary.
use crate::{Libraries, libraries::Imports};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs,
    io::Write,
    path::{Path, PathBuf},
};

mod publish;
pub use publish::{Publication, checkout, publish};
mod diff;
pub use diff::Diff;
mod trace;
pub use trace::Trace;
mod origins;
pub(crate) use origins::Origins;
mod edit;
pub use edit::{Change, Pin, edit, prepare_pin};
mod inputs;
mod workspace;
pub use workspace::{Workspace, workspace};
#[cfg(target_os = "wasi")]
mod mounts;

// Only filesystem references in package/workspace TOML use host-relative
// paths. Compiler source identities and open document URIs stay guest-local.
fn checkout_path(base: &Path, path: &Path) -> Result<PathBuf> {
    #[cfg(target_os = "wasi")]
    if let Ok(mapping) = std::env::var("NAKTAM_WASI_MOUNTS") {
        return mounts::translate(&serde_json::from_str(&mapping)?, base, path);
    }
    Ok(base.join(path))
}

pub const MANIFEST_FILE: &str = "naktam.toml";
pub const LOCK_FILE: &str = "naktam.package.lock";
const LOCK_VERSION: u32 = 2;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub package: Package,
    #[serde(default)]
    pub targets: BTreeMap<String, String>,
    #[serde(default)]
    pub dependencies: BTreeMap<String, Dependency>,
    #[serde(default, deserialize_with = "inputs::deserialize")]
    pub inputs: BTreeMap<String, crate::lock::named::Provider>,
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
    pub store: Option<String>,
    #[serde(default)]
    pub builtin: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LockFile {
    version: u32,
    #[serde(default)]
    dependencies: Imports,
    packages: BTreeMap<String, LockedPackage>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LockedPackage {
    digest: String,
    public: Vec<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    dependencies: Imports,
}

impl LockFile {
    fn package(&self, id: &str) -> Result<&LockedPackage> {
        self.packages
            .get(id)
            .with_context(|| format!("package `{id}` is not locked; run `naktam package resolve`"))
    }

    fn imports(&self, owner: &str) -> Result<&Imports> {
        if owner.is_empty() {
            Ok(&self.dependencies)
        } else {
            Ok(&self.package(owner)?.dependencies)
        }
    }
}

fn default_source() -> PathBuf {
    PathBuf::from("src")
}

pub fn read_manifest(dir: &Path) -> Result<Manifest> {
    let path = dir.join(MANIFEST_FILE);
    let bytes = fs::read(&path).with_context(|| format!("cannot read {}", path.display()))?;
    parse_manifest(
        &path,
        std::str::from_utf8(&bytes).context("manifest is not UTF-8")?,
    )
}

fn parse_manifest(path: &Path, text: &str) -> Result<Manifest> {
    let manifest: Manifest =
        toml::from_str(text).with_context(|| format!("invalid {}", path.display()))?;
    for (name, provider) in &manifest.inputs {
        provider
            .validate(name)
            .with_context(|| format!("invalid [inputs.{name}] in {}", path.display()))?;
    }
    Ok(manifest)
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

#[derive(Clone, Copy)]
pub enum Source<'a> {
    Git { url: &'a str, rev: &'a str },
    Store(&'a str),
}

pub type Fetch = fn(Source<'_>, &Path) -> Result<()>;

/// Only logical, concrete store paths are portable package identities. The
/// basename also keys the local binding, never a caller-supplied host path.
pub fn store_key(path: &str) -> Result<&str> {
    naktam_core::objects::concrete_name(path)
        .filter(|key| {
            key.split_once('-').is_some_and(|(_, name)| {
                name.strip_prefix("naktam-")
                    .is_some_and(|package| Libraries::validate_name(package).is_ok())
            })
        })
        .with_context(|| format!("invalid published package store path `{path}`"))
}

pub(crate) fn git_revision(rev: &str) -> bool {
    rev.len() == 40
        && rev
            .bytes()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

fn validate_git(name: &str, url: &str, rev: &str, fetched: bool) -> Result<()> {
    ensure!(
        git_revision(rev),
        "package `{name}` needs a full lowercase Git commit ID"
    );
    ensure!(
        url.starts_with("https://") || (!fetched && url.starts_with("file:///")),
        "unsupported Git URL for `{name}`"
    );
    Ok(())
}

type Loader<'a> = &'a dyn Fn(Source<'_>, &Path) -> Result<()>;

#[derive(Clone, Copy)]
enum Resolution<'a> {
    Staged(&'a Path, Loader<'a>),
    Offline,
    Update(Loader<'a>),
    Restore(Loader<'a>),
    Checkout(Loader<'a>),
}

/// Resolve the package graph. With no fetcher this is an offline operation and
/// requires a matching package lock whenever the manifest has dependencies.
/// Supplying a fetcher is reserved for explicit package resolve/update commands
/// and atomically refreshes the package lock.
pub fn resolve(
    dir: &Path,
    libraries: &mut Libraries,
    fetch: Option<Fetch>,
) -> Result<BTreeMap<String, PathBuf>> {
    match fetch {
        Some(fetch) => resolve_graph(dir, libraries, Resolution::Update(&fetch), None),
        None => resolve_graph(dir, libraries, Resolution::Offline, None),
    }
}

/// Restore absent checkouts but still require and verify the original graph.
pub fn restore(dir: &Path, libraries: &mut Libraries, fetch: Fetch) -> Result<()> {
    resolve_graph(dir, libraries, Resolution::Restore(&fetch), None).map(|_| ())
}

/// A portable view of declared edges, not a new lock format. In particular,
/// two aliases of one instance can be a path dependency and a Git pin.
#[derive(Default, Serialize)]
pub struct Graph {
    lock_version: Option<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    replacements: BTreeSet<String>,
    name: String,
    dependencies: BTreeMap<String, Edge>,
    packages: BTreeMap<String, Instance>,
}

#[derive(Serialize)]
struct Instance {
    name: String,
    digest: String,
    public: Vec<String>,
    dependencies: BTreeMap<String, Edge>,
}

#[derive(Serialize)]
struct Edge {
    id: String,
    #[serde(flatten)]
    pin: Option<SourcePin>,
}

// Keep repository URLs and physical mount paths out of portable reports.
#[derive(Clone, Serialize)]
#[serde(untagged)]
enum SourcePin {
    Git { rev: String },
    Store { store: String },
}

impl SourcePin {
    fn key(&self) -> &str {
        match self {
            Self::Git { rev } => rev,
            Self::Store { store } => store_key(store).expect("validated store pin"),
        }
    }
}

impl std::fmt::Display for SourcePin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Git { rev } => write!(f, "Git {rev}"),
            Self::Store { store } => write!(f, "store {store}"),
        }
    }
}

impl Edge {
    fn rev(&self) -> Option<&str> {
        match &self.pin {
            Some(SourcePin::Git { rev }) => Some(rev),
            _ => None,
        }
    }
    fn store(&self) -> Option<&str> {
        match &self.pin {
            Some(SourcePin::Store { store }) => Some(store),
            _ => None,
        }
    }
}

impl Graph {
    fn edges(&self) -> impl Iterator<Item = &Edge> {
        self.dependencies
            .values()
            .chain(self.packages.values().flat_map(|p| p.dependencies.values()))
    }

    // Follow declared aliases, not the shortest route used as an instance ID.
    fn follow(&self, route: &str) -> Option<&Edge> {
        let mut aliases = route.split(':');
        let mut edge = self.dependencies.get(aliases.next()?)?;
        for alias in aliases {
            edge = self.packages[&edge.id].dependencies.get(alias)?;
        }
        Some(edge)
    }
}

/// Report the same offline resolution used by the compiler, without reading
/// manifests again or exposing local checkout paths and acquisition URLs.
pub fn graph(dir: &Path) -> Result<Graph> {
    locked_graph(dir, &mut Libraries::default())
}

fn locked_graph(dir: &Path, libraries: &mut Libraries) -> Result<Graph> {
    let mut report = Graph::default();
    resolve_graph(dir, libraries, Resolution::Offline, Some(&mut report))?;
    Ok(report)
}

fn resolve_graph(
    dir: &Path,
    libraries: &mut Libraries,
    mode: Resolution<'_>,
    report: Option<&mut Graph>,
) -> Result<BTreeMap<String, PathBuf>> {
    let update = matches!(mode, Resolution::Update(_));
    let root = dir.canonicalize()?;
    #[cfg(unix)]
    let _writer = update.then(|| edit::writer(&root)).transpose()?;
    let package = read_manifest(&root)?;
    let lock_path = root.join(LOCK_FILE);
    let locked = if !update && lock_path.try_exists()? {
        let bytes =
            fs::read(&lock_path).with_context(|| format!("cannot read {}", lock_path.display()))?;
        let lock: LockFile =
            toml::from_str(std::str::from_utf8(&bytes).context("package lock is not UTF-8")?)
                .with_context(|| format!("invalid {}", lock_path.display()))?;
        ensure!(
            matches!(lock.version, 1 | LOCK_VERSION),
            "unsupported package lock version {}",
            lock.version
        );
        ensure!(
            lock.version != 1
                || (lock.dependencies.is_empty()
                    && lock
                        .packages
                        .values()
                        .all(|pkg| pkg.dependencies.is_empty())),
            "version 1 package lock cannot contain dependency edges"
        );
        Some(lock)
    } else {
        None
    };
    if !update && !package.dependencies.is_empty() && locked.is_none() {
        anyhow::bail!(
            "missing {}; run `naktam package resolve`",
            lock_path.display()
        );
    }
    let resolver = Resolver::discover(&root, package, libraries, mode)?;
    // Publish the entire mapping at once, never partially installed roots
    // from a failed lock check.
    let mut resolved = libraries.clone();
    let ids = resolver.routes(&root, locked.as_ref(), &mut resolved.origins)?;
    let (graph, roots) = resolver.install(&ids, &mut resolved, locked.as_ref())?;
    if let Some(report) = report {
        *report = resolver.report(&ids, &graph, locked.as_ref().map(|lock| lock.version));
    }
    if update {
        stage_lock(&lock_path, &graph)?
            .persist(&lock_path)
            .with_context(|| format!("cannot replace {}", lock_path.display()))?;
    }
    *libraries = resolved;
    Ok(roots)
}

fn source_root(root: &Path, package: &Package) -> Result<PathBuf> {
    ensure!(
        !package.source.is_absolute(),
        "package source must be relative"
    );
    let source = root.join(&package.source).canonicalize()?;
    ensure!(
        source.starts_with(root) && source.is_dir(),
        "package source must be a directory inside the package"
    );
    Ok(source)
}

/// Resolve a named target from a package manifest.
pub fn target(dir: &Path, name: &str) -> Result<PathBuf> {
    let root = dir.canonicalize()?;
    read_manifest(&root)?.target(&root, name)
}

impl Manifest {
    /// Check the public surface against an already resolved graph, without
    /// installing a consumer on disk or changing the package's own imports.
    pub fn public_entry(&self, root: &Path, libraries: &mut Libraries) -> Result<(String, String)> {
        libraries.public_consumer(&source_root(root, &self.package)?, &self.package)
    }

    /// `root` is the canonical package directory returned by `discover`.
    pub fn target(&self, root: &Path, name: &str) -> Result<PathBuf> {
        let file = self
            .targets
            .get(name)
            .with_context(|| format!("unknown package target `{name}`"))?;
        let source = source_root(root, &self.package)?;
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
}

fn stage_lock(path: &Path, lock: &LockFile) -> Result<tempfile::NamedTempFile> {
    let text = toml::to_string_pretty(lock)?;
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap_or(Path::new(".")))?;
    tmp.write_all(text.as_bytes())?;
    Ok(tmp)
}

struct Node {
    name: String,
    source: PathBuf,
    public: Vec<String>,
    dependencies: BTreeMap<String, Child>,
}

struct Child {
    dir: PathBuf,
    pin: Option<SourcePin>,
}

impl Node {
    // Take identities from the checked graph and pins from the
    // corresponding manifest edges. Neither package names nor pins are IDs.
    fn edges(&self, imports: &Imports) -> BTreeMap<String, Edge> {
        imports
            .iter()
            .map(|(alias, id)| {
                let pin = self.dependencies[alias].pin.clone();
                (
                    alias.clone(),
                    Edge {
                        id: id.clone(),
                        pin,
                    },
                )
            })
            .collect()
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Origin {
    Local,
    Git,
    Published,
}

struct Resolver<'f> {
    cache: PathBuf,
    overrides: BTreeSet<String>,
    replacements: workspace::Replacements,
    fetch: Option<Loader<'f>>,
    staged: bool,
    nodes: BTreeMap<PathBuf, Node>,
    visiting: BTreeSet<PathBuf>,
}

impl<'f> Resolver<'f> {
    // Describe installed instances with pins from the same traversal. This
    // also works for a candidate whose manifest has never been on disk.
    fn report(
        &self,
        ids: &BTreeMap<&Path, String>,
        graph: &LockFile,
        lock_version: Option<u32>,
    ) -> Graph {
        let mut report = Graph {
            lock_version,
            ..Graph::default()
        };
        for (&dir, id) in ids {
            let node = &self.nodes[dir];
            if id.is_empty() {
                report.name = node.name.clone();
                report.dependencies = node.edges(&graph.dependencies);
            } else {
                let package = &graph.packages[id];
                report.packages.insert(
                    id.clone(),
                    Instance {
                        name: node.name.clone(),
                        digest: package.digest.clone(),
                        public: package.public.clone(),
                        dependencies: node.edges(&package.dependencies),
                    },
                );
            }
        }
        report
    }

    fn discover(
        root: &Path,
        package: Manifest,
        libraries: &Libraries,
        mode: Resolution<'f>,
    ) -> Result<Self> {
        let fetch = match mode {
            Resolution::Offline => None,
            Resolution::Staged(_, f)
            | Resolution::Update(f)
            | Resolution::Restore(f)
            | Resolution::Checkout(f) => Some(f),
        };
        let mut resolver = Self::new(root, libraries, fetch);
        // Local trees already exist in the stage. Bind upstream trees
        // there as well, never in the author's working copy.
        if let Resolution::Staged(cache, _) = mode {
            resolver.cache = cache.to_owned();
            resolver.staged = true;
        }
        resolver.visit(
            root,
            package,
            if matches!(mode, Resolution::Checkout(_) | Resolution::Staged(..)) {
                Origin::Published
            } else {
                Origin::Local
            },
        )?;
        Ok(resolver)
    }

    fn new(root: &Path, libraries: &Libraries, fetch: Option<Loader<'f>>) -> Self {
        Self {
            cache: root.join(".naktam/deps"),
            overrides: libraries.names().map(str::to_owned).collect(),
            replacements: Default::default(),
            fetch,
            staged: false,
            nodes: BTreeMap::new(),
            visiting: BTreeSet::new(),
        }
    }

    // Canonical directories identify shared instances, including store links.
    fn visit(&mut self, dir: &Path, package: Manifest, origin: Origin) -> Result<()> {
        ensure!(
            self.visiting.len() < 128 && self.visiting.insert(dir.to_owned()),
            "cyclic or excessively deep package dependency at {}",
            dir.display()
        );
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
        let mut dependencies = BTreeMap::new();
        for (name, dependency) in package.dependencies {
            if dependency.builtin {
                ensure!(name == "Std", "only Std may be a builtin package");
                ensure!(
                    dependency.path.is_none()
                        && dependency.git.is_none()
                        && dependency.rev.is_none()
                        && dependency.store.is_none(),
                    "builtin Std cannot have another source"
                );
                continue;
            }
            Libraries::validate_name(name.as_str())?;
            if self.overrides.contains(&name) {
                continue;
            }
            let (child, mut child_origin) = self.child(dir, &name, &dependency, origin)?;
            let mut child = child
                .canonicalize()
                .with_context(|| format!("cannot resolve `{name}`"))?;
            if origin == Origin::Git
                && let Some(path) = &dependency.path
            {
                // Check before reading a nested manifest, including for an
                // already populated cache. Git checkouts never need symlinks.
                ensure!(
                    child != dir
                        && child == dir.join(path)
                        && !child.join(MANIFEST_FILE).is_symlink(),
                    "Git package cannot depend on local path `{name}` outside a bundled subdirectory"
                );
            }
            let mut pin = dependency
                .rev
                .map(|rev| SourcePin::Git { rev })
                .or_else(|| dependency.store.map(|store| SourcePin::Store { store }));
            if let Some(local) = self.replacements.redirect(&child) {
                child = local;
                child_origin = Origin::Local;
                pin = None;
            }
            if !self.nodes.contains_key(&child) {
                read_manifest(&child)
                    .and_then(|package| self.visit(&child, package, child_origin))
                    .with_context(|| format!("package `{name}` required by {}", dir.display()))?;
            }
            dependencies.insert(name, Child { dir: child, pin });
        }
        self.visiting.remove(dir);
        self.nodes.insert(
            dir.to_owned(),
            Node {
                name: package.package.name,
                source,
                public: package.package.public,
                dependencies,
            },
        );
        Ok(())
    }

    // Assign the shortest, then lexicographically first, route to each
    // checkout. No absolute paths or source hashes enter module identities.
    // The empty route denotes the entry package, which isn't pinned itself.
    fn routes<'a>(
        &'a self,
        root: &'a Path,
        locked: Option<&LockFile>,
        origins: &mut Origins,
    ) -> Result<BTreeMap<&'a Path, String>> {
        let mut ids = BTreeMap::from([(root, String::new())]);
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::from([root]);
        while let Some(dir) = queue.pop_front() {
            let owner = ids[dir].clone();
            for (alias, Child { dir: child, pin }) in &self.nodes[dir].dependencies {
                if ids.contains_key(child.as_path()) {
                    continue;
                }
                let id = if locked.is_some_and(|l| l.version == 1) {
                    alias.clone()
                } else if !self.overrides.is_empty()
                    && let Some(lock) = locked
                {
                    // An override may prune the shortest route to a shared
                    // node. Retain its locked name via the surviving edge.
                    lock.imports(&owner)?
                        .get(alias)
                        .with_context(|| {
                            format!("package `{alias}` is not locked; run `naktam package resolve`")
                        })?
                        .clone()
                } else if owner.is_empty() {
                    alias.clone()
                } else {
                    format!("{owner}:{alias}")
                };
                ensure!(
                    !id.is_empty() && seen.insert(id.clone()),
                    "conflicting package `{id}`; run `naktam package resolve`"
                );
                origins.record(
                    &id,
                    &self.nodes[child].name,
                    &owner,
                    alias,
                    pin.as_ref().map(ToString::to_string),
                );
                ids.insert(child, id);
                queue.push_back(child);
            }
        }
        Ok(ids)
    }

    fn install(
        &self,
        ids: &BTreeMap<&Path, String>,
        libraries: &mut Libraries,
        locked: Option<&LockFile>,
    ) -> Result<(LockFile, BTreeMap<String, PathBuf>)> {
        let legacy = locked.is_some_and(|lock| lock.version == 1);
        let mut graph = LockFile {
            version: LOCK_VERSION,
            dependencies: Imports::new(),
            packages: BTreeMap::new(),
        };
        let mut roots = BTreeMap::new();
        for (&dir, id) in ids {
            let node = &self.nodes[dir];
            let imports: Imports = node
                .dependencies
                .iter()
                .map(|(alias, child)| (alias.clone(), ids[child.dir.as_path()].clone()))
                .collect();
            if let Some(lock) = locked
                && !legacy
            {
                let expected = lock
                    .imports(id)?
                    .iter()
                    .filter(|(alias, _)| !self.overrides.contains(*alias));
                ensure!(
                    expected.eq(imports.iter()),
                    "package dependencies changed at `{}`; run `naktam package resolve`",
                    if id.is_empty() { "root" } else { id }
                );
            }
            if id.is_empty() {
                graph.dependencies = imports;
                continue;
            }
            let digest = digest_files(&node.source, legacy)?;
            if let Some(lock) = locked {
                let entry = lock.package(id)?;
                ensure!(
                    entry.digest == digest,
                    "package `{id}` source changed; run `naktam package resolve`"
                );
                ensure!(
                    entry.public == node.public,
                    "package `{id}` public module list changed; run `naktam package resolve`"
                );
            }
            let scope = (!legacy).then(|| {
                let mut scope = imports.clone();
                for name in &self.overrides {
                    scope.insert(name.clone(), name.clone());
                }
                scope
            });
            libraries.add_package(id, &node.source, &node.public, &digest, scope)?;
            roots.insert(id.clone(), node.source.clone());
            graph.packages.insert(
                id.clone(),
                LockedPackage {
                    digest,
                    public: node.public.clone(),
                    dependencies: imports,
                },
            );
        }
        if let Some(lock) = locked
            && self.overrides.is_empty()
        {
            ensure!(
                lock.packages.keys().eq(graph.packages.keys()),
                "package dependencies changed; run `naktam package resolve`"
            );
        }
        // Flat locks included every transitive name in the entry map.
        libraries.bind_entry(if legacy {
            roots.keys().map(|id| (id.clone(), id.clone())).collect()
        } else {
            graph.dependencies.clone()
        });
        Ok((graph, roots))
    }

    fn child(
        &self,
        dir: &Path,
        name: &str,
        dependency: &Dependency,
        origin: Origin,
    ) -> Result<(PathBuf, Origin)> {
        if let Some(store) = &dependency.store {
            ensure!(
                dependency.path.is_none() && dependency.git.is_none() && dependency.rev.is_none(),
                "dependency `{name}` must specify exactly one source"
            );
            let key = store_key(store)?;
            let dest = self.cache.join(key);
            if !dest.try_exists()? {
                let load = self.fetch.with_context(|| {
                    format!("missing `{name}` at {store}; run `naktam package restore`")
                })?;
                load(Source::Store(store), &dest)?;
            }
            ensure!(
                (self.staged || dest.is_symlink())
                    && dest.canonicalize()?.file_name() == Some(key.as_ref()),
                "binding for `{name}` does not match store pin {store}"
            );
            return Ok((dest, Origin::Published));
        }
        ensure!(
            origin != Origin::Published,
            "published dependency `{name}` requires a store pin"
        );
        match (&dependency.path, &dependency.git, &dependency.rev) {
            (Some(path), None, None) => {
                ensure!(
                    path.is_relative() && !path.as_os_str().is_empty(),
                    "expected a relative path for `{name}`"
                );
                if origin == Origin::Git {
                    // A subpackage travels with the pinned checkout. Never
                    // resolve a parent path or grant local privileges to it.
                    ensure!(
                        !path
                            .components()
                            .any(|part| part == std::path::Component::ParentDir),
                        "Git package cannot depend on local path `{name}` outside a bundled subdirectory"
                    );
                    return Ok((dir.join(path), Origin::Git));
                }
                Ok((checkout_path(dir, path)?, Origin::Local))
            }
            (None, Some(url), Some(rev)) => {
                validate_git(name, url, rev, origin == Origin::Git)?;
                let dest = self.cache.join(rev);
                if !dest.try_exists()? {
                    let fetch = self.fetch.with_context(|| {
                        format!("missing `{name}` at {rev}; run `naktam package restore`")
                    })?;
                    fetch(Source::Git { url, rev }, &dest)?;
                }
                Ok((dest, Origin::Git))
            }
            _ => {
                anyhow::bail!(
                    "dependency `{name}` must specify exactly one path, git/rev or store source"
                )
            }
        }
    }
}

/// Pin every Naktam source, including private and currently unlinked modules.
/// A flat package may also contain artifact pins, build outputs and snapshots;
/// those belong to separate boundaries and are not module source.
pub fn source_digest(root: &Path) -> Result<String> {
    digest_files(root, false)
}

// Version 1 also hashed non-module files, e.g. a flat library's manifest.
fn digest_files(root: &Path, legacy: bool) -> Result<String> {
    let mut files = Vec::new();
    collect_files(root, root, legacy, &mut files)?;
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

fn collect_files(
    root: &Path,
    dir: &Path,
    legacy: bool,
    files: &mut Vec<(String, PathBuf)>,
) -> Result<()> {
    for entry in fs::read_dir(dir).with_context(|| format!("cannot read {}", dir.display()))? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        if name == ".git" || name == ".naktam" {
            continue;
        }
        let kind = entry.file_type()?;
        ensure!(
            !kind.is_symlink(),
            "symbolic link in package source: {}",
            path.display()
        );
        if kind.is_dir() {
            collect_files(root, &path, legacy, files)?;
        } else if kind.is_file() && (legacy || path.extension().is_some_and(|ext| ext == "nk")) {
            let relative = path
                .strip_prefix(root)
                .unwrap()
                .to_str()
                .context("package module path must be UTF-8")?
                .replace(std::path::MAIN_SEPARATOR, "/");
            files.push((relative, path));
        }
    }
    Ok(())
}
