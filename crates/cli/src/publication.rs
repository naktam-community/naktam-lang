//! Only the explicit source commands cross the Nix boundary. An entry is a
//! store text object referencing normalized source trees, root first. Nix
//! owns references, transfer, roots and collection. Each tree is pinned by
//! its logical store path, never a repository or a physical mount point.
use super::{Bindings, LoadOptions, Object, Objects, source};
use anyhow::{Context, Result, ensure};
use naktam_core::objects::concrete_name;
use naktam_db::{Libraries, packages};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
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
        concrete_name(path).is_some() && !path.ends_with(".drv"),
        "expected a Nix store entry or its out-link: {}",
        entry.display()
    );
    Ok(path.to_owned())
}

// Nix reports logical /nix/store paths even for a diverted local store.
// Resolve the configured store once at acquisition, never during checking.
fn store_dir(uri: &str) -> Result<PathBuf> {
    let normal = Path::new("/nix/store");
    if matches!(uri, "auto" | "daemon" | "local") || uri.starts_with("daemon://") {
        return Ok(normal.into());
    }
    let local = uri
        .strip_prefix("local://")
        .context("package sources require a locally mounted Nix store; use nix copy first")?;
    let (mut root, query) = local.split_once('?').unwrap_or((local, ""));
    let mut real = None;
    for (key, value) in query.split('&').filter_map(|item| item.split_once('=')) {
        match key {
            "root" => root = value,
            "real" => real = Some(value),
            _ => (),
        }
    }
    let path = percent_encoding::percent_decode_str(real.unwrap_or(root)).decode_utf8()?;
    if path.is_empty() {
        return Ok(normal.into());
    }
    let dir = Path::new(path.as_ref());
    ensure!(
        dir.is_absolute(),
        "expected an absolute local store directory"
    );
    Ok(if real.is_some() {
        dir.into()
    } else {
        dir.join("nix/store")
    })
}

fn retain(path: &str, link: &Path) -> Result<()> {
    fs::create_dir_all(link.parent().unwrap())?;
    run(nix().args(["build", "--out-link"]).arg(link).arg(path))?;
    Ok(())
}

// Nix, not Naktam, defines both the serialization and the content address.
// Dry runs let us pin children before checking their importers, without
// adding unchecked sources to the store.
pub(super) fn address(name: &str, tree: &Path) -> Result<String> {
    run(nix()
        .args([
            "store",
            "add",
            "--dry-run",
            "--name",
            &format!("naktam-{name}"),
            "--",
        ])
        .arg(tree))
}

pub(super) struct Sources {
    dir: PathBuf,
    verified: BTreeSet<String>,
}

impl Sources {
    pub fn open() -> Result<Self> {
        let uri = run(nix().args(["config", "show", "store"]))?;
        Ok(Self {
            dir: store_dir(&uri)?,
            verified: BTreeSet::new(),
        })
    }

    // The entry describes all inputs up front. Verify them in one Nix
    // invocation, including their NAR contents and the usual trust checks.
    fn entry(&mut self, path: &str) -> Result<Vec<String>> {
        let text = run(nix().args(["store", "cat", path]))?;
        let info: serde_json::Value = serde_json::from_str(&run(nix().args([
            "path-info",
            "--json",
            "--json-format",
            "1",
            "--recursive",
            path,
        ]))?)?;
        let mut remaining: BTreeSet<String> =
            serde_json::from_value(info[path]["references"].clone())?;
        let mut pins = Vec::new();
        for tree in text.lines() {
            packages::store_key(tree)?;
            ensure!(
                remaining.remove(tree),
                "expected a distinct Nix reference for {tree}"
            );
            ensure!(
                info[tree]["ca"]
                    .as_str()
                    .is_some_and(|ca| ca.starts_with("fixed:r:sha256:"))
                    && info[tree]["references"]
                        .as_array()
                        .is_some_and(Vec::is_empty),
                "expected a content-addressed package tree: {tree}"
            );
            pins.push(tree.to_owned());
        }
        ensure!(remaining.is_empty(), "unexpected references in Nix entry");
        ensure!(!pins.is_empty(), "empty Nix entry");
        run(nix().args(["store", "verify"]).args(&pins))
            .context("cannot verify published source trees")?;
        self.verified.extend(pins.iter().cloned());
        Ok(pins)
    }

    fn tree(&self, path: &str) -> Result<PathBuf> {
        let tree = self.dir.join(packages::store_key(path)?);
        ensure!(
            tree.is_dir(),
            "missing published source {path}; copy its entry into the local Nix store first"
        );
        Ok(tree)
    }

    fn copy_root(&self, path: &str, dest: &Path) -> Result<()> {
        visit_tree(&self.tree(path)?, Some(dest))?;
        verify(dest, path)
    }

    pub fn link(&self, path: &str, dest: &Path) -> Result<()> {
        let tree = self.tree(path)?;
        visit_tree(&tree, None)?;
        if self.verified.contains(path) {
            // Content is already verified, but the name must still agree
            // with the package declared in the manifest.
            let name = packages::read_manifest(&tree)?.package.name;
            ensure!(
                path.ends_with(&format!("-naktam-{name}")),
                "unexpected package name at {path}"
            );
        } else {
            // A development pin can arrive without an entry. Recompute its
            // canonical address directly, just like the editable root copy.
            verify(&tree, path)?;
        }
        fs::create_dir_all(dest.parent().unwrap())?;
        if dest.is_symlink() && !dest.try_exists()? {
            fs::remove_file(dest)?;
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(&tree, dest)?;
        #[cfg(not(unix))]
        anyhow::bail!("published source links require Unix");
        Ok(())
    }
}

// Development projects can mix actual Git acquisitions with published
// inputs. Never send a Nix pin to Git or implicitly substitute it.
pub(super) fn fetch(source: packages::Source<'_>, dest: &Path) -> Result<()> {
    match source {
        packages::Source::Git { url, rev } => source::fetch(url, rev, dest),
        packages::Source::Store(path) => {
            Sources::open()?.link(path, dest)?;
            let root = dest
                .parent()
                .unwrap()
                .with_file_name("roots")
                .join(packages::store_key(path)?);
            if let Err(err) = retain(path, &root) {
                fs::remove_file(dest)?;
                return Err(err);
            }
            Ok(())
        }
    }
}

pub(super) fn publish(publication: &packages::Publication, dest: &Path) -> Result<()> {
    for (name, expected) in &publication.paths {
        let tree = publication
            .trees
            .path()
            .join(packages::store_key(expected)?);
        let actual = run(nix()
            .args(["store", "add", "--name", &format!("naktam-{name}"), "--"])
            .arg(tree))?;
        ensure!(
            &actual == expected,
            "staged source `{name}` changed during publication"
        );
    }
    // Nix records the absolute out-link as an indirect GC root. Never
    // rename the directory after registration or those roots go stale.
    fs::create_dir(dest)?;
    let mut links = Vec::new();
    for (key, pins) in &publication.entries {
        let link = dest.join(key);
        if let Err(error) = build_entry(pins, &link) {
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

// Never follow links or import pre-populated dependency bindings.
fn visit_tree(dir: &Path, copy: Option<&Path>) -> Result<()> {
    ensure!(
        dir.symlink_metadata()?.is_dir(),
        "expected a package directory"
    );
    if let Some(dest) = copy {
        fs::create_dir(dest)?;
    }
    for item in fs::read_dir(dir)? {
        let item = item?;
        let name = item.file_name();
        ensure!(
            name != ".git" && name != ".naktam",
            "unexpected source metadata"
        );
        let kind = item.file_type()?;
        let target = copy.map(|dir| dir.join(name));
        if kind.is_dir() {
            visit_tree(&item.path(), target.as_deref())?;
        } else {
            ensure!(kind.is_file(), "unexpected link in published source");
            if let Some(dest) = target {
                // Publication writes only non-executable files. A copy must
                // not silently normalize a changed NAR executable bit.
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    ensure!(
                        item.metadata()?.permissions().mode() & 0o100 == 0,
                        "unexpected executable in published source"
                    );
                }
                // Do not inherit read-only Nix permissions or hard-link
                // anything in the developer's editable root to the store.
                std::io::copy(
                    &mut fs::File::open(item.path())?,
                    &mut fs::File::create_new(dest)?,
                )?;
            }
        }
    }
    Ok(())
}

fn verify(tree: &Path, expected: &str) -> Result<()> {
    let package = packages::read_manifest(tree)?.package;
    Libraries::validate_name(&package.name)?;
    ensure!(
        address(&package.name, tree)? == expected,
        "published source does not match store pin {expected}"
    );
    Ok(())
}

pub(super) fn checkout(entry: &Path, dest: &Path) -> Result<()> {
    let path = entry_path(entry)?;
    let mut sources = Sources::open()?;
    let pins = sources.entry(&path)?;
    packages::checkout(
        &pins,
        dest,
        |pin, dir| sources.copy_root(pin, dir),
        |pin, link| sources.link(pin, link),
        |dir| retain(&path, &dir.join(".naktam/entry")),
    )
}

// The normal checked store writer supplies reference context. A plain text
// file passed to `nix store add` would have no references. Only numbered
// slots enter the program; paths are bound after symbolic checking.
fn build_entry(paths: &[String], link: &Path) -> Result<()> {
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
    let mut db = naktam_db::DiskProject::default();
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
        naktam_db::Bundle::verify_with_options,
    )?;
    let target = naktam_nix::build_target(&loaded.verified, loaded.inputs, "default")?;
    retain(&target, link)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn physical_store_paths_come_from_local_nix_configuration() {
        for uri in ["auto", "local", "daemon", "daemon://"] {
            assert_eq!(store_dir(uri).unwrap(), Path::new("/nix/store"));
        }
        for uri in ["local:///tmp/my%20store", "local://?root=/tmp/my%20store"] {
            assert_eq!(
                store_dir(uri).unwrap(),
                Path::new("/tmp/my store/nix/store")
            );
        }
        assert_eq!(
            store_dir("local://?root=/tmp/other&real=/tmp/objects").unwrap(),
            Path::new("/tmp/objects")
        );
        assert!(store_dir("local://relative").is_err());
        assert!(store_dir("ssh://example.invalid").is_err());
    }
}
