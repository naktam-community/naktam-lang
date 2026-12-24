use anyhow::{Context, Result, ensure};
use naktam_db::{Libraries, packages};
use std::{fs, path::Path, process::Command};

pub fn run(mut args: impl Iterator<Item = String>) -> Result<()> {
    let dir = args.next().unwrap_or_else(|| ".".into());
    ensure!(args.next().is_none(), "usage: naktam sync [DIR]");
    let root = packages::discover(Path::new(&dir))?.context("no naktam.json found")?;
    let roots = packages::resolve(&root, &mut Libraries::default(), Some(fetch))?;
    for (name, path) in roots {
        println!("{name}={}", path.display());
    }
    Ok(())
}

// Fetch only the requested commit. Keep the Git metadata out of the package
// and publish a complete checkout in one rename, never a partial download.
fn fetch(url: &str, rev: &str, dest: &Path) -> Result<()> {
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
    git(&["init", "--quiet"])?;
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
