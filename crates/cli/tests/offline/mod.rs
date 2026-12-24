use serde_json::Value;
use std::{
    path::Path,
    process::{Command, Output},
};

pub const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

pub fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir)
        .env("PATH", "")
        .env("NAKTAM_IMAGE_CACHE", "0")
        .args(args)
        .output()
        .unwrap()
}

pub fn read(dir: &Path, args: &[&str]) -> Value {
    let output = run(dir, args);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}
