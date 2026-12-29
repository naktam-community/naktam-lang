//! Publish the local portion of a source graph, preserving upstream store pins.
//! Only the staged manifests change. In particular publication never approves
//! a new dependency graph by regenerating a lock.
use super::{
    Graph, LOCK_FILE, Libraries, MANIFEST_FILE, Manifest, Resolution, Source, collect_files,
    parse_manifest, resolve_graph, source_root, store_key, validate_git,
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
    entries: BTreeMap<String, PathBuf>,
}

#[derive(Serialize)]
struct Entry {
    store: String,
}

/// Only verified snapshots leave the staging area. The first pin in each
/// entry is its root, followed by its distinct transitive store dependencies.
pub struct Publication {
    pub trees: tempfile::TempDir,
    pub paths: BTreeMap<String, String>,
    pub entries: BTreeMap<String, Vec<String>>,
}

type Address = fn(&str, &Path) -> Result<String>;

pub fn publish(
    plan: &Path,
    dest: &Path,
    address: Address,
    offline: &dyn Fn(&str, &Path) -> Result<()>,
    check: impl Fn(&Path, &Libraries) -> Result<()>,
) -> Result<Publication> {
    let plan = plan.canonicalize()?;
    let workspace = plan.parent().context("missing plan directory")?;
    let spec: Plan = toml::from_str(&fs::read_to_string(&plan)?)?;
    ensure!(
        spec.version == 1 && !spec.entries.is_empty(),
        "expected version 1 and at least one publication entry"
    );
    let trees = tempfile::tempdir_in(parent(dest).canonicalize()?)?;
    let mut publisher = Publisher {
        workspace,
        out: trees.path(),
        address,
        active: BTreeSet::new(),
        done: BTreeMap::new(),
        paths: BTreeMap::new(),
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
        entries.insert(key, vec![entry.store]);
    }
    for (name, path) in &publisher.paths {
        let root = trees.path().join(store_key(path)?);
        let mut libraries = Libraries::default();
        let mut graph = Graph::default();
        resolve_graph(
            &root,
            &mut libraries,
            Resolution::Staged(trees.path(), &|source, dest| match source {
                Source::Store(path) => offline(path, dest),
                Source::Git { .. } => anyhow::bail!("published dependency requires a store pin"),
            }),
            Some(&mut graph),
        )
        .and_then(|_| check(&root, &libraries))
        .with_context(|| format!("checking published package `{name}`"))?;
        for pins in entries.values_mut().filter(|pins| &pins[0] == path) {
            pins.extend(dependencies(&graph).into_iter().map(str::to_owned));
        }
    }
    Ok(Publication {
        paths: publisher.paths,
        trees,
        entries,
    })
}

struct Publisher<'a> {
    workspace: &'a Path,
    out: &'a Path,
    address: Address,
    active: BTreeSet<PathBuf>,
    done: BTreeMap<PathBuf, String>,
    paths: BTreeMap<String, String>,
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
                store: self.paths[name].clone(),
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
        let tree = self.out.join(name);
        ensure!(
            !self.paths.contains_key(name) && !tree.try_exists()?,
            "duplicate publication package name `{name}`"
        );
        fs::create_dir(&tree)?;
        // Keep the original input declarations, not their resolved views.
        let mut text: toml::Table = toml::from_str(&original)?;
        for (alias, dep) in &package.dependencies {
            let path = match (dep.builtin, &dep.path, &dep.git, &dep.rev, &dep.store) {
                (true, None, None, None, None) if alias == "Std" => continue,
                (false, None, None, None, Some(store)) => {
                    store_key(store)?;
                    continue;
                }
                (false, None, Some(url), Some(rev), None) => {
                    validate_git(alias, url, rev, true)?;
                    anyhow::bail!(
                        "publish `{name}:{alias}` first and pin its store path; publication never fetches Git"
                    )
                }
                (false, Some(path), None, None, None)
                    if path.is_relative() && !path.as_os_str().is_empty() =>
                {
                    path
                }
                _ => {
                    anyhow::bail!("expected a local path or store pin for `{name}:{alias}`")
                }
            };
            let child = self.visit(&dir.join(path))?;
            text["dependencies"][alias] = toml::Value::try_from(child)?;
        }
        fs::write(tree.join(MANIFEST_FILE), toml::to_string(&text)?)?;
        copy_sources(&dir, &package, &tree, self.out)?;
        // Ask Nix for the content address without registering anything.
        // The staged importer's manifest can now name the exact child.
        let store = (self.address)(name, &tree)?;
        fs::rename(tree, self.out.join(store_key(&store)?))?;
        self.active.remove(&dir);
        self.done.insert(dir, name.clone());
        self.paths.insert(name.clone(), store.clone());
        Ok(Entry { store })
    }
}

// Match the v2 source digest's file selection. Do not stage artifact locks,
// snapshots, previous checkouts or unrelated workspace files.
fn copy_sources(dir: &Path, package: &Manifest, tree: &Path, out: &Path) -> Result<()> {
    let lock = dir.join(LOCK_FILE);
    ensure!(!lock.is_symlink(), "cannot publish a symlinked source lock");
    if lock.try_exists()? {
        fs::write(tree.join(LOCK_FILE), fs::read(lock)?)?;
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
        let target = tree.join(relative).join(path);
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
        fs::write(tree.join("main.nk"), fs::read(dir.join("main.nk"))?)?;
    }
    Ok(())
}

fn dependencies(graph: &Graph) -> BTreeSet<&str> {
    graph.edges().filter_map(super::Edge::store).collect()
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
    copy_root: impl FnOnce(&str, &Path) -> Result<()>,
    link: impl Fn(&str, &Path) -> Result<()>,
    retain: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
    let (path, deps) = pins.split_first().context("empty package entry")?;
    store_key(path)?;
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
    copy_root(path, &root)?;
    ensure!(
        !root.join(".naktam").try_exists()?,
        "package entry contains .naktam"
    );
    let mut graph = Graph::default();
    resolve_graph(
        &root,
        &mut Libraries::default(),
        Resolution::Checkout(&|source, dest| match source {
            Source::Store(path) => {
                ensure!(
                    deps.binary_search_by(|pin| pin.as_str().cmp(path)).is_ok(),
                    "store pin {path} is not in the Nix entry"
                );
                link(path, dest)
            }
            Source::Git { .. } => anyhow::bail!("published dependency requires a store pin"),
        }),
        Some(&mut graph),
    )?;
    ensure!(
        dependencies(&graph)
            .into_iter()
            .eq(deps.iter().map(String::as_str)),
        "Nix entry does not match the locked source closure"
    );
    vacant()?;
    fs::rename(&root, dest).with_context(|| format!("cannot install {}", dest.display()))?;
    // Nix records the absolute location of a GC root. Register it only
    // after the rename, rolling the verified checkout back on failure.
    if let Err(error) = retain(dest) {
        fs::rename(dest, &root).context("cannot roll back unrooted checkout")?;
        return Err(error);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retention_failure_does_not_leave_an_unrooted_checkout() {
        let parent = tempfile::tempdir().unwrap();
        let dest = parent.path().join("client");
        let err = checkout(
            &[format!("/nix/store/{}-naktam-Example", "a".repeat(32))],
            &dest,
            |_, root| {
                fs::create_dir_all(root.join("src"))?;
                fs::write(root.join(MANIFEST_FILE), "[package]\nname = 'Example'\n")?;
                Ok(())
            },
            |_, _| panic!("unexpected dependency"),
            |root| {
                assert_eq!(root, dest);
                anyhow::bail!("failed to register root")
            },
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "failed to register root");
        assert!(!dest.exists());
    }
}
