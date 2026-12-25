use std::{fs, path::Path, process::Command};

fn write(root: &Path, file: &str, text: &str) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn run(dir: &Path, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn package_targets_public_modules_and_offline_locking_work_together() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(
        root,
        "lib/naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \"src\"\npublic = [\"Api.nk\"]\n",
    );
    write(root, "lib/src/Api.nk", "{ value = 41 }");
    write(
        root,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \"src\"\npublic = []\n\n[targets]\ndefault = \"Main.nk\"\n\n[dependencies.Lib]\npath = \"../lib\"\n",
    );
    write(
        root,
        "app/src/Main.nk",
        "!{ L = \"Lib/Api.nk\" }\nmain = L.value + 1\n",
    );

    let resolved = run(&root.join("app"), &["package", "resolve"]);
    assert!(
        resolved.status.success(),
        "{}",
        String::from_utf8_lossy(&resolved.stderr)
    );
    assert!(root.join("app/naktam.package.lock").is_file());

    let checked = run(&root.join("app"), &["eval", "App:default"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&checked.stdout).trim(), "42");

    write(root, "lib/src/Api.nk", "{ value = 99 }");
    let stale = run(&root.join("app"), &["check", "App:default"]);
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("source changed"));
}

#[test]
fn package_private_modules_are_not_importable() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(
        root,
        "lib/naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \"src\"\npublic = [\"Api.nk\"]\n",
    );
    write(root, "lib/src/Api.nk", "{ value = 41 }");
    write(root, "lib/src/Secret.nk", "{ value = 42 }");
    write(
        root,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \"src\"\npublic = []\n\n[targets]\ndefault = \"Main.nk\"\n\n[dependencies.Lib]\npath = \"../lib\"\n",
    );
    write(
        root,
        "app/src/Main.nk",
        "!{ L = \"Lib/Secret.nk\" }\nmain = L.value\n",
    );
    let resolved = run(&root.join("app"), &["package", "resolve"]);
    assert!(
        resolved.status.success(),
        "{}",
        String::from_utf8_lossy(&resolved.stderr)
    );
    let checked = run(&root.join("app"), &["check", "App:default"]);
    assert!(!checked.status.success());
    assert!(String::from_utf8_lossy(&checked.stderr).contains("is private"));
}

#[test]
fn package_init_creates_the_declared_layout() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("demo");
    let output = run(temp.path(), &["package", "init", "demo"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(root.join("naktam.toml").is_file());
    assert!(root.join("src").is_dir());
    assert!(
        String::from_utf8_lossy(&fs::read(root.join("naktam.toml")).unwrap())
            .contains("name = \"demo\"")
    );
}
