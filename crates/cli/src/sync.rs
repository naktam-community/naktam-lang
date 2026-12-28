use anyhow::{Context, Result, ensure};
use naktam_db::{Libraries, packages};
use std::{fs, io::Write, path::Path, process::Command};

pub fn run(args: impl Iterator<Item = String>) -> Result<()> {
    let (mut locked, mut offline, mut entry) = (false, false, None);
    for arg in args {
        match arg.as_str() {
            "--locked" if !locked => locked = true,
            "--offline" if !offline => offline = true,
            _ if !arg.starts_with('-') && entry.is_none() => entry = Some(arg),
            _ => anyhow::bail!(
                "usage: naktam sync [DIR] or naktam sync [--locked] [--offline] [FILE]"
            ),
        }
    }
    if !locked && !offline {
        return package(std::iter::once("resolve".to_owned()).chain(entry));
    }
    let mut db = naktam_db::Database::default();
    let super::Loaded {
        bundle,
        inputs,
        catalog,
        ..
    } = super::load(
        &mut db,
        entry.unwrap_or_else(|| ".".into()),
        Libraries::default(),
        None,
        super::LoadOptions {
            snapshot: super::snapshot::Mode::Off,
            verbose: false,
            mode: super::Bindings::Locked,
            fetch: (!offline).then_some(fetch),
        },
    )?;
    super::acquire::restore(bundle, &catalog, &inputs, offline)
}

pub fn package(mut args: impl Iterator<Item = String>) -> Result<()> {
    let action = args.next().unwrap_or_else(|| "resolve".into());
    let (mut dirs, mut json) = (Vec::new(), false);
    for arg in args {
        match arg.as_str() {
            "--json" if matches!(action.as_str(), "graph" | "diff") && !json => json = true,
            _ if !arg.starts_with('-') => dirs.push(arg),
            _ => anyhow::bail!(
                "usage: naktam package init|resolve|update [DIR], package graph [DIR] [--json] or package diff LEFT RIGHT [--json]"
            ),
        }
    }
    if action == "diff" {
        let [left, right] = dirs.as_slice() else {
            anyhow::bail!("usage: naktam package diff LEFT RIGHT [--json]");
        };
        let read = |dir: &str| {
            let root = packages::discover(Path::new(dir))?.context("no naktam.toml found")?;
            packages::graph(&root)
        };
        let a = read(left).with_context(|| format!("left package: {left}"))?;
        let b = read(right).with_context(|| format!("right package: {right}"))?;
        let report = a.diff(&b);
        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            print!("{report}");
        }
        return Ok(());
    }
    ensure!(dirs.len() <= 1, "usage: naktam package {action} [DIR]");
    let dir = Path::new(dirs.first().map_or(".", String::as_str));
    match action.as_str() {
        "init" => init(dir),
        "resolve" | "update" => {
            let root = packages::discover(dir)?.context("no naktam.toml found")?;
            let roots = packages::resolve(&root, &mut Libraries::default(), Some(fetch))?;
            for (name, path) in roots {
                println!("{name}={}", path.display());
            }
            Ok(())
        }
        "graph" => {
            let root = packages::discover(dir)?.context("no naktam.toml found")?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&packages::graph(&root)?)?
                );
                return Ok(());
            }
            let mut libraries = Libraries::default();
            let roots = packages::resolve(&root, &mut libraries, None)?;
            for (name, path) in roots {
                let digest = libraries
                    .package_digest(&name)
                    .context("missing package digest")?;
                println!("{name} {digest} {}", path.display());
            }
            Ok(())
        }
        _ => {
            anyhow::bail!(
                "unknown package command `{action}`; use init, resolve, update, graph or diff"
            )
        }
    }
}

fn init(dir: &Path) -> Result<()> {
    let root = if dir.exists() {
        dir.canonicalize()?
    } else {
        fs::create_dir_all(dir)?;
        dir.canonicalize()?
    };
    let manifest = root.join(packages::MANIFEST_FILE);
    ensure!(!manifest.exists(), "{} already exists", manifest.display());
    let name = root
        .file_name()
        .and_then(|s| s.to_str())
        .context("package directory must have a UTF-8 name")?
        .replace('-', "_");
    naktam_db::Libraries::validate_name(&name)?;
    fs::create_dir_all(root.join("src"))?;
    let entry = root.join("src/Main.nk");
    if !entry.try_exists()? {
        fs::File::create_new(entry)?.write_all(b"main = store (pure \"Hello, world!\")\n")?;
    }
    fs::write(
        manifest,
        format!(
            "[package]\nname = {name:?}\nsource = \"src\"\npublic = []\n\n[targets]\ndefault = \"Main.nk\"\n"
        ),
    )?;
    println!("initialized package `{name}`");
    Ok(())
}

// Fetch only the requested commit. Keep the Git metadata out of the package
// and publish a complete checkout in one rename, never a partial download.
pub(super) fn fetch(url: &str, rev: &str, dest: &Path) -> Result<()> {
    let cache = dest.parent().unwrap();
    fs::create_dir_all(cache)?;
    let tmp = tempfile::tempdir_in(cache)?;
    let git = |args: &[&str]| -> Result<Vec<u8>> {
        let output = Command::new("git")
            .current_dir(tmp.path())
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .args([
                "-c",
                "core.hooksPath=/dev/null",
                "-c",
                "core.symlinks=false",
                "-c",
                "core.autocrlf=false",
            ])
            .args(args)
            .output()
            .context("cannot run git for naktam sync")?;
        ensure!(
            output.status.success(),
            "git {} failed: {}",
            args[0],
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(output.stdout)
    };
    git(&["init", "--quiet", "--object-format=sha1"])?;
    git(&[
        "fetch",
        "--depth=1",
        "--no-tags",
        "--no-recurse-submodules",
        "--",
        url,
        rev,
    ])?;
    ensure!(
        git(&["rev-parse", "FETCH_HEAD^{commit}"])? == format!("{rev}\n").as_bytes(),
        "expected commit {rev}"
    );
    git(&["checkout", "--quiet", "--detach", rev])?;
    fs::remove_dir_all(tmp.path().join(".git"))?;
    fs::rename(tmp.path(), dest).with_context(|| format!("cannot install {}", dest.display()))?;
    Ok(())
}
