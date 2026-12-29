//! Publication uses only disposable local Nix stores.
use std::{collections::BTreeMap, fs, path::Path, process::Command};

fn put(root: &Path, name: &str, text: &str) {
    let path = root.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn cli(root: &Path, args: &[&str], error: Option<&str>) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(root)
        .env("GIT_ALLOW_PROTOCOL", "")
        .env("NIX_REMOTE", root.join("private-store"))
        .env(
            "NIX_CONFIG",
            "extra-experimental-features = nix-command\nsubstituters =",
        )
        .args(args)
        .output()
        .unwrap();
    if let Some(reason) = error {
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
    } else {
        assert!(out.status.success(), "{out:?}");
    }
    String::from_utf8(out.stdout).unwrap()
}

fn key(path: &str) -> &str {
    naktam_db::packages::store_key(path).unwrap()
}

fn workspace(root: &Path) {
    put(
        root,
        "plan.toml",
        "version = 1\n[entries]\nclient = 'app'\nother = 'other'\n",
    );
    put(
        root,
        "lib/naktam.toml",
        "[package]\nname = 'Lib'\npublic = ['Api.nk']\n",
    );
    put(root, "lib/src/Api.nk", "{ n = 42 }");
    put(
        root,
        "app/naktam.toml",
        "[package]\nname = 'App'\n[targets]\ndefault = 'Main.nk'\n[dependencies.Alias]\npath = '../lib'\n",
    );
    put(
        root,
        "app/src/Main.nk",
        "!{ A = \"Alias/Api.nk\" }\nmain = A.n",
    );
    put(
        root,
        "other/naktam.toml",
        "[package]\nname = 'Other'\nsource = '.'\n",
    );
    put(root, "other/main.nk", "main = 7");
    cli(root, &["package", "resolve", "app"], None);
}

fn publish(d: &Path, plan: &str, dest: &str) -> BTreeMap<String, String> {
    let report = cli(d, &["package", "publish", plan, dest], None);
    report
        .lines()
        .map(|line| {
            let (name, path) = line.split_once(' ').unwrap();
            (name.to_owned(), path.to_owned())
        })
        .collect()
}

#[test]
#[ignore = "requires Nix with local store support"]
fn deterministic_source_closure_replays_and_propagates_only_changed_pins() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let work = d.join("work");
    workspace(&work);
    let original = fs::read(work.join("app/naktam.toml")).unwrap();
    let approved = fs::read(work.join("app/naktam.package.lock")).unwrap();
    put(&work, "app/src/naktam.lock", "not for distribution");
    put(&work, "other/.naktam/ignored.nk", "ignored");
    put(&work, "lib/src/notes.txt", "not module source");
    let first = publish(d, "work/plan.toml", "release");
    assert_eq!(first.len(), 3);
    assert_eq!(fs::read(work.join("app/naktam.toml")).unwrap(), original);
    assert_eq!(
        fs::read(work.join("app/naktam.package.lock")).unwrap(),
        approved
    );
    assert_eq!(fs::read_dir(d.join("release")).unwrap().count(), 2);
    let entry = |dir: &str, key: &str| fs::read_link(d.join(dir).join(key)).unwrap();
    let copy = d.join("relocated");
    workspace(&copy);
    assert_eq!(publish(d, "relocated/plan.toml", "again"), first);
    assert_eq!(entry("again", "client"), entry("release", "client"));
    // A changed library must be approved locally before its new store path and
    // its importer's new edge can be distributed.
    put(&work, "lib/src/Api.nk", "{ n = 43 }");
    cli(
        d,
        &["package", "publish", "work/plan.toml", "stale"],
        Some("source changed"),
    );
    assert!(!d.join("stale").exists());
    assert_eq!(
        fs::read(work.join("app/naktam.package.lock")).unwrap(),
        approved
    );
    cli(&work, &["package", "resolve", "app"], None);
    let after = publish(d, "work/plan.toml", "new");
    assert_ne!(after["Lib"], first["Lib"]);
    assert_ne!(after["App"], first["App"]);
    assert_eq!(after["Other"], first["Other"]);

    fs::remove_dir_all(work).unwrap();
    assert_eq!(entry("new", "other"), entry("release", "other"));
    assert_ne!(entry("new", "client"), entry("release", "client"));
    cli(
        d,
        &["package", "checkout", "release/client", "consumer"],
        None,
    );
    assert!(!d.join("consumer/.git").exists());
    assert_eq!(
        entry("consumer/.naktam", "entry"),
        entry("release", "client")
    );
    let lib = d.join("consumer/.naktam/deps").join(key(&first["Lib"]));
    assert!(lib.is_symlink());
    let shared = lib.canonicalize().unwrap();
    assert!(shared.starts_with(d.join("private-store/nix/store")));
    assert!(!shared.join(".git").exists());
    cli(
        d,
        &["package", "checkout", "release/client", "second"],
        None,
    );
    assert_eq!(
        d.join("second/.naktam/deps")
            .join(key(&first["Lib"]))
            .canonicalize()
            .unwrap(),
        shared
    );
    put(d, "second/src/Main.nk", "main = 17");
    assert_eq!(cli(d, &["eval", "second"], None).trim(), "17");
    put(
        d,
        "override.toml",
        &format!("[replace]\nAlias = '{}'", shared.display()),
    );
    cli(
        d,
        &["eval", "consumer", "--workspace", "override.toml"],
        Some("outside the package cache"),
    );
    put(d, "override.toml", "[replace]\nAlias = 'relocated/lib'");
    put(d, "relocated/lib/src/Api.nk", "{ n = 88 }");
    assert_eq!(
        cli(
            d,
            &["eval", "consumer", "--workspace", "override.toml"],
            None
        )
        .trim(),
        "88"
    );
    assert!(
        !d.join("consumer/.naktam/deps")
            .join(key(&first["Lib"]))
            .join("src/notes.txt")
            .exists()
    );
    assert!(!d.join("consumer/src/naktam.lock").exists());
    assert_eq!(
        fs::read(d.join("consumer/naktam.package.lock")).unwrap(),
        approved
    );
    fs::remove_dir_all(d.join("consumer/.naktam/deps")).unwrap();
    fs::remove_dir_all(d.join("release")).unwrap();
    cli(d, &["package", "restore", "consumer"], None);
    assert_eq!(lib.canonicalize().unwrap(), shared);
    fs::remove_file(&lib).unwrap();
    cli(
        d,
        &["sync", "--offline", "consumer"],
        Some("package restore"),
    );
    assert!(!lib.exists());
    cli(d, &["sync", "--locked", "consumer"], None);
    assert_eq!(lib.canonicalize().unwrap(), shared);
    assert_eq!(cli(d, &["eval", "consumer"], None).trim(), "42");
}

#[test]
#[ignore = "requires Nix with local store support"]
fn publication_rejects_invalid_or_ambiguous_sources_without_installing() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let work = d.join("work");
    workspace(&work);
    let reject = |reason| {
        cli(
            d,
            &["package", "publish", "work/plan.toml", "release"],
            Some(reason),
        );
        assert!(!d.join("release").exists());
    };
    cli(
        d,
        &["package", "publish", "work/plan.toml", "work/app/src/bad"],
        Some("inside package source"),
    );
    put(&work, "app/src/Main.nk", "main = missingName");
    reject("missingName");
    workspace(&work);
    put(
        &work,
        "other/naktam.toml",
        "[package]\nname = 'Lib'\nsource = '.'",
    );
    reject("duplicate publication package name");
    put(
        &work,
        "app/naktam.toml",
        "[package]\nname = 'App'\n[dependencies]\nA = { path = '.' }",
    );
    reject("cyclic");
    put(
        &work,
        "app/naktam.toml",
        "[package]\nname = 'App'\n[dependencies]\nA = { path = '../..' }",
    );
    reject("outside publication workspace");
    put(
        &work,
        "app/naktam.toml",
        "[package]\nname = 'App'\n[dependencies]\nA = { git = 'https://example.invalid/lib', rev = 'HEAD' }",
    );
    reject("full lowercase Git commit ID");
    put(
        &work,
        "app/naktam.toml",
        &format!(
            "[package]\nname = 'App'\n[dependencies]\nA = {{ git = 'file:///lib', rev = '{}' }}",
            "a".repeat(40)
        ),
    );
    reject("unsupported Git URL");
    put(
        &work,
        "app/naktam.toml",
        &format!(
            "[package]\nname = 'App'\n[dependencies]\nA = {{ git = 'https://example.invalid/lib', rev = '{}' }}",
            "b".repeat(40)
        ),
    );
    reject("publication never fetches Git");
    put(d, "release/keep", "original");
    cli(
        d,
        &["package", "publish", "work/plan.toml", "release"],
        Some("already exists"),
    );
    assert_eq!(
        fs::read_to_string(d.join("release/keep")).unwrap(),
        "original"
    );
}

#[test]
#[ignore = "requires Nix with local store support"]
fn downstream_replays_pins_without_adopting_or_trusting_workspace_copies() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let work = d.join("work");
    workspace(&work);
    let pins = publish(d, "work/plan.toml", "release");
    let lib = &pins["Lib"];
    let manifest = |store: &str| {
        format!(
            "[package]\nname = 'Downstream'\n[targets]\ndefault = 'Main.nk'\n[dependencies]\nAlias = {{ store = '{store}' }}"
        )
    };
    put(&work, "app/naktam.toml", &manifest(lib));
    put(&work, "plan.toml", "version = 1\n[entries]\nclient = 'app'");
    cli(d, &["package", "resolve", "work/app"], None);
    let lock = work.join("app/naktam.package.lock");
    let approved = fs::read(&lock).unwrap();
    let dependency = work.join("app/.naktam/deps").join(key(lib));
    assert!(dependency.is_symlink());
    let shared = dependency.canonicalize().unwrap();
    assert!(shared.starts_with(d.join("private-store/nix/store")));
    assert!(work.join("app/.naktam/roots").join(key(lib)).is_symlink());
    let cmd = ["package", "publish", "work/plan.toml", "down"];
    // Substitute a mutable local copy; never edit the shared Nix tree.
    fs::remove_file(&dependency).unwrap();
    put(&dependency, "src/Api.nk", "{ n = 99 }");
    cli(
        d,
        &["package", "graph", "work/app"],
        Some("does not match store pin"),
    );
    // Publication uses the store, never the local working copies.
    let local = cli(d, &cmd, None);
    assert!(local.starts_with("Downstream ") && local.lines().count() == 1);
    assert_eq!(
        fs::read_to_string(dependency.join("src/Api.nk")).unwrap(),
        "{ n = 99 }"
    );
    assert_eq!(fs::read(&lock).unwrap(), approved);
    // Preserve, rather than regenerate, the reviewed dependency digest.
    put(&work, "app/naktam.toml", &manifest(&pins["Other"]));
    cli(
        d,
        &["package", "publish", "work/plan.toml", "stale"],
        Some("source changed"),
    );
    assert!(!d.join("stale").exists());
    fs::remove_dir_all(&work).unwrap();
    fs::remove_dir_all(d.join("release")).unwrap();
    cli(d, &["package", "checkout", "down/client", "fresh"], None);
    assert_eq!(
        d.join("fresh/.naktam/deps")
            .join(key(lib))
            .canonicalize()
            .unwrap(),
        shared
    );
    assert_eq!(cli(d, &["eval", "fresh"], None).trim(), "42");
    assert!(cli(d, &["package", "why", "Alias", "fresh"], None).contains(&format!("store {lib}")));
}

#[test]
fn checkout_requires_a_store_entry_and_has_no_cache_or_network_switch() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    put(d, "index.toml", "untrusted");
    cli(
        d,
        &["package", "checkout", "index.toml", "consumer"],
        Some("expected a Nix store entry"),
    );
    cli(
        d,
        &["package", "checkout", "index.toml", "consumer", "--offline"],
        Some("usage:"),
    );
    for action in ["bundle", "inventory", "import", "cache"] {
        cli(d, &["package", action], Some("unknown package command"));
    }
    assert!(!d.join("consumer").exists());
    assert!(!d.join("private-store").exists());
}

#[test]
fn malformed_store_pins_fail_before_acquisition() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir(root.join("src")).unwrap();
    for (source, error) in [
        ("store = '../lib'", "invalid published package store path"),
        (
            "store = '/nix/store/fake-naktam-Lib'",
            "invalid published package store path",
        ),
        (
            "store = '/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-naktam-Lib/src'",
            "invalid published package store path",
        ),
        (
            "store = '/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-naktam-Lib', path = '../lib'",
            "exactly one source",
        ),
    ] {
        put(
            root,
            "naktam.toml",
            &format!("[package]\nname = 'App'\n[dependencies]\nLib = {{ {source} }}"),
        );
        cli(root, &["package", "resolve"], Some(error));
        assert!(!root.join("naktam.package.lock").exists());
        assert!(!root.join("private-store").exists());
    }
}

#[test]
#[ignore = "requires Nix with local store support"]
fn store_pins_preserve_sharing_and_split_identical_module_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    put(
        root,
        "publish.toml",
        "version = 1\n[entries]\nlib = 'lib'\n",
    );
    put(
        root,
        "lib/src/Api.nk",
        "Token ::= { Mk : Token; }\ntake : Token -> Nat\ntake = x => 1\n{ Mk, take }",
    );
    let publish_lib = |dir: &str, extra: &str| {
        // Changing a target changes the package identity but neither the
        // module bytes nor the list of public modules.
        put(
            root,
            "lib/naktam.toml",
            &format!("[package]\nname='Lib'\npublic=['Api.nk']\n{extra}"),
        );
        publish(root, "publish.toml", dir)["Lib"].clone()
    };
    let a = publish_lib("first", "");
    let b = publish_lib("second", "[targets]\napi='Api.nk'\n");
    assert_ne!(a, b);
    for (app, other) in [("shared", &a), ("split", &b)] {
        put(
            root,
            &format!("{app}/naktam.toml"),
            &format!(
                "[package]\nname='Client'\n[targets]\ndefault='Main.nk'\n[dependencies]\nA={{store='{a}'}}\nB={{store='{other}'}}\n"
            ),
        );
        put(
            root,
            &format!("{app}/src/Main.nk"),
            "!{ X = \"A/Api.nk\", Y = \"B/Api.nk\" }\nmain = X.take Y.Mk",
        );
        cli(root, &["package", "resolve", app], None);
    }
    cli(root, &["check", "shared"], None);
    cli(root, &["check", "split"], Some("Package split"));
    let diff = cli(
        root,
        &["package", "diff", "shared", "split", "--json"],
        None,
    );
    let diff: serde_json::Value = serde_json::from_str(&diff).unwrap();
    assert_eq!(diff["changes"][0]["field"], "store");
    assert_eq!(diff["changes"][0]["before"], a);
    assert_eq!(diff["changes"][0]["after"], b);
    assert!(diff["splits"]["A"].is_object());
}
