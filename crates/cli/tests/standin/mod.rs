//! Compile a real stand-in once per test binary. It must take arbitrary argv
//! (including Nix CLI flags), run with an empty PATH and never ship with the CLI.
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command, sync::OnceLock};

pub fn install(path: impl AsRef<Path>) {
    static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
    let bytes = IMAGE.get_or_init(|| {
        let tmp = tempfile::tempdir().unwrap();
        let exe = tmp.path().join("standin");
        let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let status = Command::new(compiler)
            .arg("--edition=2024")
            .arg(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/standin/main.rs"
            ))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap();
        assert!(status.success());
        fs::read(exe).unwrap()
    });
    fs::write(&path, bytes).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}
