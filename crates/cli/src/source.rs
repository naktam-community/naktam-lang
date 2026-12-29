//! Explicit acquisition of genuine Git source and artifact inputs.
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path, process::Command};

pub(super) fn fetch(url: &str, rev: &str, dest: &Path) -> Result<()> {
    let parent = dest.parent().unwrap();
    fs::create_dir_all(parent)?;
    let tmp = tempfile::tempdir_in(parent)?;
    let git = Git { dir: tmp.path() };
    git.run(&["init", "--quiet", "--object-format=sha1", "--template="])?;
    git.run(&[
        "fetch",
        "--depth=1",
        "--no-tags",
        "--no-recurse-submodules",
        "--",
        url,
        rev,
    ])?;
    ensure!(
        git.run(&["rev-parse", "FETCH_HEAD^{commit}"])? == format!("{rev}\n").as_bytes(),
        "expected commit {rev}"
    );
    git.run(&["checkout", "--quiet", "--detach", rev])?;
    fs::remove_dir_all(git.dir.join(".git"))?;
    fs::rename(git.dir, dest).with_context(|| format!("cannot install {}", dest.display()))
}

struct Git<'a> {
    dir: &'a Path,
}

impl Git<'_> {
    fn run(&self, args: &[&str]) -> Result<Vec<u8>> {
        let mut cmd = Command::new("git");
        cmd.current_dir(self.dir)
            .env_remove("GIT_DIR")
            .env_remove("GIT_COMMON_DIR")
            .env_remove("GIT_NAMESPACE")
            .env_remove("GIT_SHALLOW_FILE")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .env_remove("GIT_OBJECT_DIRECTORY")
            .env_remove("GIT_ALTERNATE_OBJECT_DIRECTORIES")
            .args([
                "-c",
                "core.hooksPath=/dev/null",
                "-c",
                "core.symlinks=false",
                "-c",
                "core.autocrlf=false",
            ])
            .args(args);
        let output = cmd.output().context("cannot run git for a pinned source")?;
        ensure!(
            output.status.success(),
            "git {} failed: {}",
            args[0],
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(output.stdout)
    }
}
