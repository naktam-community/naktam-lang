//! Nix integration uses only disposable local stores. No Git transport.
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

fn workspace(root: &Path) {
    put(
        root,
        "plan.toml",
        "version = 1\nbase = 'https://example.invalid/git/'\n[entries]\nclient = 'app'\nother = 'other'\n",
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
            let (name, rev) = line.split_once(' ').unwrap();
            (name.to_owned(), rev.to_owned())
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
    // A changed library must be approved locally before its new commit and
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
    assert!(
        !d.join("consumer/.naktam/deps")
            .join(&first["Lib"])
            .join("src/notes.txt")
            .exists()
    );
    assert!(!d.join("consumer/src/naktam.lock").exists());
    assert_eq!(
        fs::read(d.join("consumer/naktam.package.lock")).unwrap(),
        approved
    );
    fs::remove_dir_all(d.join("consumer/.naktam/deps")).unwrap();
    cli(
        d,
        &[
            "package",
            "restore",
            "consumer",
            "--upstream",
            "release/other",
        ],
        Some("no published source"),
    );
    cli(
        d,
        &[
            "package",
            "restore",
            "consumer",
            "--upstream",
            "release/client",
        ],
        None,
    );
    assert_eq!(cli(d, &["eval", "consumer"], None).trim(), "42");
}

#[test]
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
    let manifest = |rev: &str| {
        format!(
            "[package]\nname = 'Downstream'\n[targets]\ndefault = 'Main.nk'\n[dependencies]\nAlias = {{ git = 'https://example.invalid/git/Lib', rev = '{rev}' }}"
        )
    };
    put(&work, "app/naktam.toml", &manifest(lib));
    put(
        &work,
        "plan.toml",
        "version = 1\nbase = 'https://downstream.invalid/'\n[entries]\nclient = 'app'",
    );
    cli(
        d,
        &[
            "package",
            "resolve",
            "work/app",
            "--upstream",
            "release/client",
        ],
        None,
    );
    let lock = work.join("app/naktam.package.lock");
    let approved = fs::read(&lock).unwrap();
    let dependency = work.join("app/.naktam/deps").join(lib);
    assert!(dependency.exists());
    let cmd = ["package", "publish", "work/plan.toml", "down"];
    // Only the exact commit can supply the source, not a local checkout
    // (even an unmodified one) or the development copy under work/lib.
    cli(d, &cmd, Some("no published source"));
    assert!(!d.join("down").exists());
    put(&dependency, "src/Api.nk", "{ n = 99 }");
    let local = cli(
        d,
        &[
            "package",
            "publish",
            "work/plan.toml",
            "down",
            "--upstream",
            "release/client",
        ],
        None,
    );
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
        &[
            "package",
            "publish",
            "work/plan.toml",
            "stale",
            "--upstream",
            "release/other",
        ],
        Some("source changed"),
    );
    assert!(!d.join("stale").exists());
    fs::remove_dir_all(&work).unwrap();
    fs::remove_dir_all(d.join("release")).unwrap();
    cli(d, &["package", "checkout", "down/client", "fresh"], None);
    assert_eq!(cli(d, &["eval", "fresh"], None).trim(), "42");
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
