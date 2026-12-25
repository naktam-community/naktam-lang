mod offline;
use offline::{ROOT, read, run};
use std::{fs, path::Path};

fn write(root: &Path, file: &str, text: &str) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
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
    let root = temp.path().join("my-project");
    let output = run(temp.path(), &["package", "init", "my-project"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(root.join("naktam.toml").is_file());
    assert!(root.join("src").is_dir());
    assert!(
        String::from_utf8_lossy(&fs::read(root.join("naktam.toml")).unwrap())
            .contains("name = \"my_project\"")
    );
    assert!(
        run(&root, &["check", "my_project:default"])
            .status
            .success()
    );
    assert!(run(&root, &["graph"]).status.success());
    write(temp.path(), "existing/src/Main.nk", "main = 42");
    assert!(
        run(temp.path(), &["package", "init", "existing"])
            .status
            .success()
    );
    assert_eq!(run(temp.path(), &["eval", "existing"]).stdout, b"42\n");
}

#[test]
fn review_and_construction_choose_the_same_package_entry() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(
        root,
        "naktam.toml",
        "[package]\nname = 'Client'\n[targets]\ndefault = 'Main.nk'\nheaders = 'Main.nk'\n",
    );
    write(
        root,
        "src/Main.nk",
        "!{ O = \"Std/Object.nk\", lib : O.ProducerRef = \"lib\" }\nmain = pure (O.select lib \"dev\")",
    );
    write(
        root,
        "src/naktam.lock",
        "# naktam.lock v2\nlib=drv:/nix/store/lib.drv\n",
    );
    let graph = read(root, &["graph", "src/Main.nk"]);
    let external = read(Path::new(ROOT), &["graph", root.to_str().unwrap()]);
    assert_eq!(external["outputs"], graph["outputs"]);
    for entry in ["Client:headers", "."] {
        let actual = read(root, &["graph", entry]);
        assert_eq!(actual["outputs"], graph["outputs"]);
        let diff = read(root, &["diff", entry, "src/Main.nk", "--json"]);
        assert_eq!(diff["exports"]["default"]["status"], "unchanged");
        let why = read(root, &["why", entry, "default", "input:lib", "--json"]);
        assert_eq!(why["paths"][0][0]["dependency"], "input:lib");
    }
}

#[test]
fn public_modules_are_exact_paths_relative_to_the_owning_source_root() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(
        root,
        "naktam.toml",
        "[package]\nname = 'App'\nsource = '.'\n[dependencies]\nLib = { path = 'vendor' }\n",
    );
    write(
        root,
        "vendor/naktam.toml",
        "[package]\nname = 'Upstream'\npublic = ['Lib/Api.nk']\n",
    );
    write(
        root,
        "vendor/src/Lib/Api.nk",
        "!{ P = \"Private.nk\" }\n{ value = P.value }",
    );
    write(root, "vendor/src/Lib/Private.nk", "{ value = 42 }");
    write(root, "vendor/src/Api.nk", "{ value = 99 }");
    assert!(run(root, &["package", "resolve"]).status.success());
    let eval = |import: &str| {
        write(
            root,
            "main.nk",
            &format!("!{{ A = \"{import}.nk\" }}\nmain = A.value"),
        );
        run(root, &["eval"])
    };
    for name in ["Lib/Lib/Api", "vendor/src/Lib/Api"] {
        let output = eval(name);
        assert_eq!(output.stdout, b"42\n", "{output:?}");
    }
    for name in ["Lib/Api", "vendor/src/Lib/Private"] {
        let output = eval(name);
        assert!(!output.status.success(), "{name} was unexpectedly visible");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("is private"),
            "{output:?}"
        );
    }
}

#[test]
fn flat_source_lock_depends_on_modules_not_generated_state() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    write(
        root,
        "app/naktam.toml",
        "[package]\nname = 'App'\nsource = '.'\n[dependencies]\nLib = { path = '../lib' }\n",
    );
    write(
        root,
        "lib/naktam.toml",
        "[package]\nname = 'Lib'\nsource = '.'\npublic = ['Api.nk']\n",
    );
    write(root, "lib/Api.nk", "{ value = 42 }");
    write(root, "lib/Private.nk", "{ value = 0 }");
    write(
        root,
        "app/main.nk",
        "!{ A = \"Lib/Api.nk\" }\nmain = A.value",
    );
    assert!(run(root, &["package", "resolve", "app"]).status.success());
    let lock = root.join("app/naktam.package.lock");
    let before = fs::read(&lock).unwrap();
    assert!(run(root, &["package", "resolve", "lib"]).status.success());
    write(
        root,
        "lib/naktam.lock",
        "# naktam.lock v2\nother=store:/nix/store/unrelated\n",
    );
    write(root, "lib/naktam.sources", "some unrelated snapshot");
    let result = run(root, &["eval", "app/main.nk"]);
    assert_eq!(result.stdout, b"42\n", "{result:?}");
    assert_eq!(fs::read(&lock).unwrap(), before);
    write(root, "lib/Private.nk", "{ value = 1 }");
    let result = run(root, &["eval", "app/main.nk"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("source changed"));
    write(
        root,
        "app/naktam.toml",
        "[package]\nname = 'App'\nsource = '.'\n",
    );
    let stale = run(root, &["package", "graph", "app"]);
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("dependencies changed"));
    assert!(run(root, &["package", "resolve", "app"]).status.success());
    assert!(run(root, &["package", "graph", "app"]).status.success());
}
