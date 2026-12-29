//! Publish the local portion of a source graph, preserving upstream Git pins.
//! Only the staged manifests change. In particular publication never approves
//! a new dependency graph by regenerating a lock.
use super::{
    Graph, LOCK_FILE, Libraries, Loader, MANIFEST_FILE, Manifest, Resolution, collect_files,
    parse_manifest, resolve_graph, source_root, validate_git,
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    version: u32,
    base: String,
    entries: BTreeMap<String, PathBuf>,
}

#[derive(Serialize)]
struct Entry {
    git: String,
    rev: String,
}

/// Only verified snapshots leave the staging area. The first pin in each
/// entry is its root, followed by its distinct transitive Git dependencies.
pub struct Publication {
    pub trees: tempfile::TempDir,
    pub revisions: BTreeMap<String, String>,
    pub entries: BTreeMap<String, Vec<String>>,
}

type Commit = fn(&Path) -> Result<String>;

pub fn publish(
    plan: &Path,
    dest: &Path,
    commit: Commit,
    offline: Loader<'_>,
    check: impl Fn(&Path, &Libraries) -> Result<()>,
) -> Result<Publication> {
    let plan = plan.canonicalize()?;
    let workspace = plan.parent().context("missing plan directory")?;
    let spec: Plan = toml::from_str(&fs::read_to_string(&plan)?)?;
    ensure!(
        spec.version == 1 && !spec.entries.is_empty(),
        "expected version 1 and at least one publication entry"
    );
    ensure!(
        spec.base
            .strip_prefix("https://")
            .is_some_and(|s| !s.starts_with('/'))
            && spec.base.ends_with('/')
            && !spec.base.contains(['?', '#', '@'])
            && !spec
                .base
                .contains(|c: char| c.is_whitespace() || c.is_control()),
        "expected an HTTPS repository base ending in /"
    );
    let trees = tempfile::tempdir_in(parent(dest).canonicalize()?)?;
    let mut publisher = Publisher {
        workspace,
        base: &spec.base,
        out: trees.path(),
        commit,
        active: BTreeSet::new(),
        done: BTreeMap::new(),
        revisions: BTreeMap::new(),
    };
    let mut entries = BTreeMap::new();
    for (key, path) in spec.entries {
        ensure!(
            naktam_syntax::provider_name(&key),
            "invalid package entry `{key}`"
        );
        ensure!(path.is_relative(), "expected a relative path for `{key}`");
        let entry = publisher
            .visit(&workspace.join(path))
            .with_context(|| format!("publishing `{key}`"))?;
        entries.insert(key, vec![entry.rev]);
    }
    for (name, rev) in &publisher.revisions {
        let root = trees.path().join(rev);
        let mut libraries = Libraries::default();
        let mut graph = Graph::default();
        resolve_graph(
            &root,
            &mut libraries,
            Resolution::Staged(trees.path(), offline),
            Some(&mut graph),
        )
        .and_then(|_| check(&root, &libraries))
        .with_context(|| format!("checking published package `{name}`"))?;
        for pins in entries.values_mut().filter(|pins| &pins[0] == rev) {
            pins.extend(dependencies(&graph).into_iter().map(str::to_owned));
        }
    }
    Ok(Publication {
        revisions: publisher.revisions,
        trees,
        entries,
    })
}

struct Publisher<'a> {
    workspace: &'a Path,
    base: &'a str,
    out: &'a Path,
    commit: Commit,
    active: BTreeSet<PathBuf>,
    done: BTreeMap<PathBuf, String>,
    revisions: BTreeMap<String, String>,
}

impl Publisher<'_> {
    fn visit(&mut self, dir: &Path) -> Result<Entry> {
        let dir = dir
            .canonicalize()
            .with_context(|| format!("cannot resolve {}", dir.display()))?;
        ensure!(
            dir.starts_with(self.workspace),
            "package outside publication workspace: {}",
            dir.display()
        );
        if let Some(name) = self.done.get(&dir) {
            return Ok(Entry {
                git: format!("{}{name}", self.base),
                rev: self.revisions[name].clone(),
            });
        }
        ensure!(
            self.active.len() < 128 && self.active.insert(dir.clone()),
            "cyclic or excessively deep publication graph"
        );
        let file = dir.join(MANIFEST_FILE);
        ensure!(!file.is_symlink(), "cannot publish a symlinked manifest");
        let original = fs::read_to_string(&file)?;
        let package = parse_manifest(&file, &original)?;
        let name = &package.package.name;
        Libraries::validate_name(name)?;
        let repo = self.out.join(name);
        ensure!(
            !self.revisions.contains_key(name) && !repo.try_exists()?,
            "duplicate publication package name `{name}`"
        );
        fs::create_dir(&repo)?;
        // Keep the original input declarations, not their resolved views.
        let mut text: toml::Table = toml::from_str(&original)?;
        for (alias, dep) in &package.dependencies {
            let path = match (dep.builtin, &dep.path, &dep.git, &dep.rev) {
                (true, None, None, None) if alias == "Std" => continue,
                (false, None, Some(url), Some(rev)) => {
                    // The published importer will itself be a fetched package.
                    // In particular it cannot ask a consumer for file:/// pins.
                    validate_git(alias, url, rev, true)?;
                    continue;
                }
                (false, Some(path), None, None)
                    if path.is_relative() && !path.as_os_str().is_empty() =>
                {
                    path
                }
                _ => {
                    anyhow::bail!("expected a local path or pinned Git source for `{name}:{alias}`")
                }
            };
            let child = self.visit(&dir.join(path))?;
            text["dependencies"][alias] = toml::Value::try_from(child)?;
        }
        fs::write(repo.join(MANIFEST_FILE), toml::to_string(&text)?)?;
        copy_sources(&dir, &package, &repo, self.out)?;
        let rev = (self.commit)(&repo)?;
        let git = format!("{}{name}", self.base);
        validate_git(name, &git, &rev, true)?;
        fs::rename(repo, self.out.join(&rev))?;
        self.active.remove(&dir);
        self.done.insert(dir, name.clone());
        self.revisions.insert(name.clone(), rev.clone());
        Ok(Entry { git, rev })
    }
}

// Match the v2 source digest's file selection. Do not stage artifact locks,
// snapshots, previous checkouts or unrelated workspace files.
fn copy_sources(dir: &Path, package: &Manifest, repo: &Path, out: &Path) -> Result<()> {
    let lock = dir.join(LOCK_FILE);
    ensure!(!lock.is_symlink(), "cannot publish a symlinked source lock");
    if lock.try_exists()? {
        fs::write(repo.join(LOCK_FILE), fs::read(lock)?)?;
    }
    let source = source_root(dir, &package.package)?;
    let relative = source.strip_prefix(dir)?;
    ensure!(
        dir.join(&package.package.source) == source
            && !relative
                .components()
                .any(|c| matches!(c, Component::Normal(n) if n == ".git" || n == ".naktam")),
        "invalid publication source directory"
    );
    ensure!(
        !out.canonicalize()?.starts_with(&source),
        "publication destination inside package source"
    );
    let mut files = Vec::new();
    collect_files(&source, &source, false, &mut files)?;
    for (path, original) in files {
        let target = repo.join(relative).join(path);
        fs::create_dir_all(target.parent().unwrap())?;
        fs::write(target, fs::read(original)?)?;
    }
    if source != dir
        && !package.targets.contains_key("default")
        && dir.join("main.nk").try_exists()?
    {
        ensure!(
            !dir.join("main.nk").is_symlink(),
            "cannot publish a symlinked main.nk"
        );
        fs::write(repo.join("main.nk"), fs::read(dir.join("main.nk"))?)?;
    }
    Ok(())
}

fn dependencies(graph: &Graph) -> BTreeSet<&str> {
    graph.git_pins().collect()
}

fn parent(dest: &Path) -> &Path {
    dest.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

/// Materialize exactly one entry. No partial tree becomes visible, even if
/// the final transitive pin or the root lock fails verification.
pub fn checkout(
    pins: &[String],
    dest: &Path,
    load: impl Fn(&str, &Path) -> Result<()>,
) -> Result<()> {
    let (rev, deps) = pins.split_first().context("empty package entry")?;
    ensure!(super::git_revision(rev), "invalid entry revision");
    let vacant = || -> Result<()> {
        ensure!(
            !dest.try_exists()? && !dest.is_symlink(),
            "{} already exists",
            dest.display()
        );
        Ok(())
    };
    vacant()?;
    let tmp = tempfile::tempdir_in(parent(dest))?;
    let root = tmp.path().join("entry");
    load(rev, &root)?;
    ensure!(
        !root.join(".naktam").try_exists()?,
        "package entry contains .naktam"
    );
    let mut graph = Graph::default();
    resolve_graph(
        &root,
        &mut Libraries::default(),
        Resolution::Checkout(&|_, rev, path| load(rev, path)),
        Some(&mut graph),
    )?;
    ensure!(
        dependencies(&graph)
            .into_iter()
            .eq(deps.iter().map(String::as_str)),
        "Nix entry does not match the locked source closure"
    );
    vacant()?;
    fs::rename(&root, dest).with_context(|| format!("cannot install {}", dest.display()))
}
