//! Only the explicit source commands cross the Nix boundary. An entry is a
//! store text object referencing normalized source trees, root first. Nix
//! owns the references, transfer, roots and collection; Git IDs remain pins.
use super::{Bindings, LoadOptions, Object, Objects, source};
use anyhow::{Context, Result, ensure};
use naktam_core::objects::store_name;
use naktam_db::{Libraries, packages};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Seek,
    path::Path,
    process::Command,
};

fn run(cmd: &mut Command) -> Result<String> {
    let result = cmd
        .output()
        .with_context(|| format!("cannot run {cmd:?}"))?;
    ensure!(
        result.status.success(),
        "{cmd:?} failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(String::from_utf8(result.stdout)?.trim_end().to_owned())
}

fn nix() -> Command {
    let mut cmd = Command::new("nix");
    cmd.arg("--offline");
    cmd
}

fn entry_path(entry: &Path) -> Result<String> {
    // A private local store has the same logical /nix/store paths even when
    // the out-link is dangling in the process's own mount namespace.
    let path = if entry.is_symlink() {
        fs::read_link(entry)?
    } else {
        entry.to_owned()
    };
    let path = path.to_str().context("invalid entry path")?;
    ensure!(
        store_name(path).is_some(),
        "expected a Nix store entry or its out-link: {}",
        entry.display()
    );
    Ok(path.to_owned())
}

#[derive(Default)]
pub(super) struct Sources(BTreeMap<String, String>);

impl Sources {
    pub fn read(entries: &[String]) -> Result<Self> {
        let mut sources = Self::default();
        for entry in entries {
            sources.include(Path::new(entry))?;
        }
        Ok(sources)
    }

    fn include(&mut self, entry: &Path) -> Result<Vec<String>> {
        let path = entry_path(entry)?;
        let text = run(nix().args(["store", "cat", &path]))?;
        let references = run(Command::new("nix-store").args(["--query", "--references", &path]))?;
        let mut remaining: BTreeSet<_> = references.lines().collect();
        let mut pins = Vec::new();
        for tree in text.lines() {
            let rev = store_name(tree)
                .and_then(|name| name.split_once("-naktam-"))
                .map(|(_, rev)| rev)
                .filter(|rev| packages::git_revision(rev))
                .context("invalid package tree in Nix entry")?;
            ensure!(
                remaining.remove(tree),
                "expected a distinct Nix reference for {tree}"
            );
            pins.push(rev.to_owned());
            if let Some(old) = self.0.insert(rev.into(), tree.into()) {
                ensure!(old == tree, "conflicting Nix sources for {rev}");
            }
        }
        ensure!(remaining.is_empty(), "unexpected references in Nix entry");
        ensure!(!pins.is_empty(), "empty Nix entry");
        Ok(pins)
    }

    pub fn install(&self, rev: &str, dest: &Path) -> Result<()> {
        let tree = self
            .0
            .get(rev)
            .with_context(|| format!("no published source for {rev} in the supplied entries"))?;
        let parent = dest.parent().unwrap();
        fs::create_dir_all(parent)?;
        let tmp = tempfile::tempdir_in(parent)?;
        let root = tmp.path().join("tree");
        // Use Nix's NAR reader, not a host path guessed from NIX_REMOTE.
        let mut nar = tempfile::tempfile()?;
        let result = nix()
            .args(["store", "dump-path", tree])
            .stdout(nar.try_clone()?)
            .output()?;
        ensure!(
            result.status.success(),
            "cannot read {tree}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        nar.rewind()?;
        run(Command::new("nix-store")
            .arg("--restore")
            .arg(&root)
            .stdin(nar))?;
        check_tree(&root)?;
        ensure!(
            source::commit(&root)? == rev,
            "published source does not match commit {rev}"
        );
        fs::rename(root, dest)?;
        Ok(())
    }

    pub fn publish(mut self, publication: &packages::Publication, dest: &Path) -> Result<()> {
        for rev in publication.revisions.values() {
            let path = run(nix()
                .args(["store", "add", "--name", &format!("naktam-{rev}"), "--"])
                .arg(publication.trees.path().join(rev)))?;
            self.0.insert(rev.clone(), path);
        }
        // Nix records the absolute out-link as an indirect GC root. Never
        // rename the directory after registration or those roots go stale.
        fs::create_dir(dest)?;
        let mut links = Vec::new();
        for (key, pins) in &publication.entries {
            let paths = pins
                .iter()
                .map(|rev| self.0[rev].as_str())
                .collect::<Vec<_>>();
            let link = dest.join(key);
            if let Err(error) = build_entry(&paths, &link) {
                for path in links {
                    let _ = fs::remove_file(path);
                }
                let _ = fs::remove_dir(dest);
                return Err(error.context(format!("publishing Nix entry `{key}`")));
            }
            links.push(link);
        }
        Ok(())
    }
}

// Never let a supplied source configure Git, substitute a dependency
// checkout or follow links outside the restored tree before pin verification.
fn check_tree(dir: &Path) -> Result<()> {
    ensure!(
        dir.symlink_metadata()?.is_dir(),
        "expected a package directory"
    );
    for item in fs::read_dir(dir)? {
        let item = item?;
        let name = item.file_name();
        ensure!(
            name != ".git" && name != ".naktam",
            "unexpected source metadata"
        );
        let kind = item.file_type()?;
        if kind.is_dir() {
            check_tree(&item.path())?;
        } else {
            ensure!(kind.is_file(), "unexpected link in published source");
        }
    }
    Ok(())
}

pub(super) fn checkout(entry: &Path, dest: &Path) -> Result<()> {
    let mut sources = Sources::default();
    let pins = sources.include(entry)?;
    packages::checkout(&pins, dest, |rev, path| sources.install(rev, path))
}

// The normal checked store writer supplies reference context. A plain text
// file passed to `nix store add` would have no references. Only numbered
// slots enter the program; paths are bound after symbolic checking.
fn build_entry(paths: &[&str], link: &Path) -> Result<()> {
    let mut inputs = Objects::new();
    let mut imports = Vec::new();
    let mut lines = Vec::new();
    for (i, path) in paths.iter().enumerate() {
        imports.push(format!("p{i} : O.StoreRef = \"p{i}\""));
        lines.push(format!("${{refStore p{i}}}"));
        inputs.insert(format!("p{i}"), Object::Store(path.to_string()));
    }
    let program = format!(
        "!{{ O = \"Std/Object.nk\", {} }}\nmain = store (pure \"{}\")\n",
        imports.join(", "),
        lines.join("\\n")
    );
    let mut db = naktam_db::Database::default();
    let loaded = super::verify_source(
        &mut db,
        "publication.nk".into(),
        program,
        Libraries::default(),
        Some(inputs),
        LoadOptions {
            snapshot: super::snapshot::Mode::Off,
            verification: Default::default(),
            workspace: None,
            mode: Bindings::Explicit,
            fetch: None,
        },
    )?;
    let target = naktam_nix::build_target(&loaded.verified, loaded.inputs, "default")?;
    run(nix().args(["build", "--out-link"]).arg(link).arg(target))?;
    Ok(())
}
