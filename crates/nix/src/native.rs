//! AOT linking is part of explicit registration. No compiler, source file,
//! project directory or evaluator is present in the builder closure.
use super::*;
use naktam_eval::Native;
use std::{env, fs};

pub(super) fn client() -> Result<String> {
    let path = env::var_os("NAKTAM_RPC_CLIENT")
        .map(std::path::PathBuf::from)
        .or_else(|| {
            env::split_paths(&env::var_os("PATH")?).find_map(|p| p.join("nix").canonicalize().ok())
        })
        .context("deferred Build requires a Nix builder RPC client")?;
    let path = path.to_str().context("non-UTF-8 Nix client path")?;
    ensure!(
        path.strip_suffix("/bin/nix")
            .and_then(concrete_name)
            .is_some(),
        "deferred Build requires NAKTAM_RPC_CLIENT=/nix/store/…/bin/nix"
    );
    Ok(path.into())
}

pub(super) fn link(native: &Native) -> Result<(String, BTreeSet<String>)> {
    let dir = tempfile::tempdir()?;
    let exe = dir.path().join("builder");
    let mut compiler = Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-name=naktam_builder",
            "-Cpanic=abort",
            "-Cstrip=symbols",
            "-o",
        ])
        .arg(&exe)
        .arg("-")
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .context("native Build requires rustc at registration")?;
    compiler
        .stdin
        .take()
        .unwrap()
        .write_all(native.source.as_bytes())?;
    let result = compiler.wait_with_output()?;
    ensure!(
        result.status.success(),
        "native Build compilation: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    let result = Command::new("ldd")
        .arg(&exe)
        .output()
        .context("finding native builder libraries")?;
    ensure!(
        result.status.success(),
        "cannot determine native builder closure"
    );
    let mut libs = BTreeSet::new();
    for part in std::str::from_utf8(&result.stdout)?
        .split_whitespace()
        .filter(|x| x.starts_with('/'))
    {
        let root = part
            .strip_prefix("/nix/store/")
            .and_then(|p| p.split_once('/'))
            .context("native Build requires a Nix-provisioned Rust toolchain")?
            .0;
        let path = format!("/nix/store/{root}");
        ensure!(
            concrete_name(&path).is_some(),
            "invalid native library reference"
        );
        libs.insert(path);
    }
    Ok((register_image(&fs::read(exe)?)?, libs))
}
