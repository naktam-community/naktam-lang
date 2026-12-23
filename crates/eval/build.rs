//! The only external link of the continuation runtime happens here, when
//! building the compiler. No project data is available to this build.
use std::{env, path::PathBuf, process::Command};
fn main() {
    println!("cargo:rerun-if-changed=src/residual");
    println!("cargo:rerun-if-changed=../core/src/objects.rs");
    println!("cargo:rerun-if-changed=../native/src/abi.rs");
    println!("cargo:rerun-if-env-changed=NK_STATIC");
    build("runtime");
    build("writer");
}

fn build(name: &str) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(name);
    let mut cmd = Command::new(env::var_os("RUSTC").unwrap());
    if let Some(dir) = env::var_os("NK_STATIC") {
        cmd.arg("-L").arg(dir);
    }
    cmd.args([
        "--edition=2024",
        "--target=x86_64-unknown-linux-gnu",
        "-Ctarget-feature=+crt-static",
        "-Crelocation-model=pic",
        "-Cpanic=abort",
        "-Copt-level=2",
        "-Cstrip=symbols",
        "-Clink-arg=-Wl,--build-id=none",
    ]);
    if name == "runtime" {
        cmd.args([
            "-Clink-arg=-Wl,--section-start=.nkcode=0x1000000",
            "-Clink-arg=-Wl,--section-start=.nkdata=0x10000000",
        ]);
    }
    let status = cmd
        .arg(format!("src/residual/{name}.rs"))
        .arg("-o")
        .arg(out)
        .status()
        .unwrap();
    assert!(
        status.success(),
        "building the static {name} requires x86_64 Linux Rust and static libc (NK_STATIC)"
    );
}
