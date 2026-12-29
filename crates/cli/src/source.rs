//! Explicit Git acquisition and the canonical parentless package snapshot.
use anyhow::{Context, Result, ensure};
use std::{fs, path::Path, process::Command};

pub(super) fn fetch(url: &str, rev: &str, dest: &Path) -> Result<()> {
    let parent = dest.parent().unwrap();
    fs::create_dir_all(parent)?;
    let tmp = tempfile::tempdir_in(parent)?;
    let git = Git {
        dir: tmp.path(),
        isolated: false,
    };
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

// A parentless snapshot has the same ID whenever its files (including
// dependency pins) are identical, independent of workstation or wall clock.
pub(super) fn commit(repo: &Path) -> Result<String> {
    let git = Git {
        dir: repo,
        isolated: true,
    };
    git.run(&[
        "init",
        "--quiet",
        "--object-format=sha1",
        "--template=",
        "--initial-branch=release",
    ])?;
    git.run(&["add", "--force", "--all"])?;
    git.run(&[
        "commit",
        "--quiet",
        "--no-gpg-sign",
        "-m",
        "Naktam package snapshot",
    ])?;
    let rev = String::from_utf8(git.run(&["rev-parse", "HEAD"])?)?
        .trim()
        .to_string();
    fs::remove_dir_all(repo.join(".git"))?;
    Ok(rev)
}

struct Git<'a> {
    dir: &'a Path,
    isolated: bool,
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
        if self.isolated {
            // User Git configuration must not change snapshot identities.
            cmd.env("GIT_ALLOW_PROTOCOL", "")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env_remove("GIT_CONFIG_COUNT")
                .env_remove("GIT_CONFIG_PARAMETERS");
        }
        if args[0] == "commit" {
            for role in ["AUTHOR", "COMMITTER"] {
                cmd.env(format!("GIT_{role}_NAME"), "Naktam")
                    .env(format!("GIT_{role}_EMAIL"), "publication@naktam.invalid")
                    .env(format!("GIT_{role}_DATE"), "2000-01-01T00:00:00Z");
            }
        }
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
