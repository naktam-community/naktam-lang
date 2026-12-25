//! Source snapshots are checked with no Nix executable, store access or network.
mod offline;
use offline::{ROOT, read, run};
use serde_json::Value;
use std::{fs, path::Path};

fn ok(dir: &Path, args: &[&str]) {
    let output = run(dir, args);
    assert!(
        output.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stdout.is_empty());
}

fn fails(dir: &Path, args: &[&str], expected: &str) {
    let output = run(dir, args);
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && output.stdout.is_empty() && err.contains(expected),
        "{args:?}: {err}"
    );
}

fn project(dir: &Path) {
    fs::create_dir_all(dir.join("client")).unwrap();
    fs::create_dir_all(dir.join("provider/lib")).unwrap();
    fs::write(
        dir.join("client/main.nk"),
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", A = "Api.nk", L = "Vendor/lib/Leaf.nk" }
main = pure { default = A.forward tool, alias = L.forward tool }"#,
    )
    .unwrap();
    fs::write(
        dir.join("client/Api.nk"),
        "!{ L = \"Vendor/lib/Leaf.nk\" }\n{ forward = L.forward }",
    )
    .unwrap();
    fs::write(
        dir.join("provider/lib/Leaf.nk"),
        "!{ Object = \"Std/Object.nk\", B = \"Std/Bool.nk\" }\nunused = True\nforward = (d : Object.ProducerRef) => d\n{ forward }",
    )
    .unwrap();
    fs::write(
        dir.join("client/naktam.lock"),
        "# naktam.lock v3\ntool=drv:/nix/store/tool.drv\nother=drv:/nix/store/a.drv^out^dev\n",
    )
    .unwrap();
}

#[test]
fn freeze_tracks_the_linked_closure_without_changing_the_construction() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    project(dir);
    let entry = "client/main.nk";
    let lib = "Vendor=provider";
    let snapshot = dir.join("client/naktam.sources");
    fails(
        dir,
        &["check", entry, "--library", lib, "--frozen"],
        "naktam.sources",
    );
    let graph = read(dir, &["graph", entry, "--library", lib]);
    ok(dir, &["freeze", entry, "--library", lib]);
    let original = fs::read_to_string(&snapshot).unwrap();
    assert!(!original.contains(dir.to_str().unwrap()));
    assert!(!original.contains("/nix/store"));
    let manifest: Value = serde_json::from_str(&original).unwrap();
    assert_eq!(manifest["version"], 1);
    for name in [
        "project/main.nk",
        "project/Api.nk",
        "library/Vendor/lib/Leaf.nk",
        "Std/Bool.nk",
    ] {
        assert!(original.contains(name), "{original}");
    }
    assert_eq!(
        manifest["modules"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|m| m["name"] == "library/Vendor/lib/Leaf.nk")
            .count(),
        1
    );
    fs::write(dir.join("provider/Unused.nk"), "invalid but not imported").unwrap();
    assert_eq!(
        graph,
        read(dir, &["graph", entry, "--library", lib, "--frozen"])
    );
    fs::rename(dir.join("provider"), dir.join("elsewhere")).unwrap();
    fs::rename(dir.join("client"), dir.join("moved")).unwrap();
    let lib = "Vendor=elsewhere";
    let entry = "moved/main.nk";
    ok(
        dir,
        &["check", "--frozen", "--reduced", entry, "--library", lib],
    );
    ok(
        dir,
        &["freeze", entry, "--library", lib, "--output", "again.json"],
    );
    assert_eq!(
        original,
        fs::read_to_string(dir.join("again.json")).unwrap()
    );
    let leaf = dir.join("elsewhere/lib/Leaf.nk");
    fs::write(
        &leaf,
        fs::read_to_string(&leaf)
            .unwrap()
            .replace("unused = True", "unused = False"),
    )
    .unwrap();
    fails(
        dir,
        &["graph", entry, "--library", lib, "--frozen"],
        "Vendor/lib/Leaf.nk",
    );
    let edited = read(dir, &["graph", entry, "--library", lib]);
    assert_eq!(edited["outputs"], graph["outputs"]);
    assert_eq!(edited["nodes"], graph["nodes"]);
}

#[test]
fn frozen_inputs_are_typed_and_a_failed_check_cannot_replace_a_snapshot() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("main.nk"),
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", other : Object.StoreRef = "other" } main = pure { default = tool }"#,
    )
    .unwrap();
    let pins = dir.join("naktam.lock");
    fs::write(
        &pins,
        "# naktam.lock v3\ntool=drv:/nix/store/tool.drv\nother=drv:/nix/store/data.drv^out^dev\n",
    )
    .unwrap();
    ok(dir, &["freeze"]);
    let snapshot = dir.join("naktam.sources");
    let original = fs::read(&snapshot).unwrap();
    fs::write(
        &pins,
        "# naktam.lock v3\nother=drv:/nix/store/data.drv^out^dev\ntool=drv:/nix/store/tool.drv\n",
    )
    .unwrap();
    ok(dir, &["check", "--frozen"]);
    for (different, message) in [
        ("drv:/nix/store/data.drv^bin^dev", "object bindings changed"),
        ("drv:/nix/store/data.drv^out^out", "object bindings changed"),
        ("store:/nix/store/data.drv", "object bindings changed"),
        (
            "drv:/nix/store/data.drv",
            "expected Std.Object.StoreRef, found Drv",
        ),
    ] {
        fs::write(
            &pins,
            format!("# naktam.lock v3\nother={different}\ntool=drv:/nix/store/tool.drv\n"),
        )
        .unwrap();
        for cmd in ["check", "graph", "add", "build"] {
            fails(dir, &[cmd, "--frozen"], message);
        }
    }
    fs::write(dir.join("main.nk"), "main : Nat\nmain = True").unwrap();
    fails(dir, &["freeze"], "Type mismatch");
    assert_eq!(original, fs::read(&snapshot).unwrap());
    fails(dir, &["check", "--frozen"], "Type mismatch");
}

#[test]
fn review_checks_each_snapshot_and_does_not_read_paths_from_it() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let a = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" } main = pure { default = tool }"#;
    fs::write(dir.join("main.nk"), a).unwrap();
    fs::write(dir.join("next.nk"), format!("-- comment\n{a}")).unwrap();
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v2\ntool=drv:/nix/store/tool.drv\n",
    )
    .unwrap();
    ok(dir, &["freeze"]);
    ok(dir, &["freeze", "next.nk", "--output", "other.json"]);
    let diff = read(
        dir,
        &[
            "diff",
            ".",
            "next.nk",
            "--left-frozen",
            "--right-frozen=other.json",
            "--json",
        ],
    );
    assert_eq!(diff["exports"]["default"]["status"], "unchanged");
    fails(
        dir,
        &["diff", ".", "next.nk", "--frozen", "--json"],
        "right project",
    );
    fails(
        dir,
        &["diff", ".", ".", "--frozen", "--left-frozen"],
        "duplicate",
    );
    fails(dir, &["check", "--frozen="], "expected");
    fails(dir, &["freeze", "--frozen"], "cannot use");
    let why = read(
        dir,
        &[
            "why",
            "next.nk",
            "default",
            "input:tool",
            "--frozen=other.json",
            "--json",
        ],
    );
    assert_eq!(why["status"], "direct");
    let path = dir.join("naktam.sources");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for (field, value, message) in [
        (
            "checker",
            serde_json::json!("different"),
            "checker mismatch",
        ),
        ("version", serde_json::json!(2), "unsupported"),
        (
            "unknown",
            serde_json::json!(true),
            "invalid source snapshot",
        ),
        ("modules", serde_json::json!([]), "unexpected source"),
        (
            "modules",
            serde_json::json!([original["modules"][0], original["modules"][0]]),
            "duplicate source",
        ),
    ] {
        let mut altered = original.clone();
        altered[field] = value;
        fs::write(&path, altered.to_string()).unwrap();
        fails(
            dir,
            &["why", ".", "--dependents", "tool", "--frozen"],
            message,
        );
    }
    let mut altered = original;
    altered["modules"][0]["imports"] = serde_json::json!(["/must/not/be/opened"]);
    fs::write(path, altered.to_string()).unwrap();
    fails(
        dir,
        &["diff", ".", ".", "--left-frozen", "--json"],
        "resolved imports changed",
    );
}

#[test]
fn frozen_downstream_catalog_selects_the_same_nine_producers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = Path::new(ROOT);
    fs::copy(
        root.join("examples/downstream/main.nk"),
        dir.join("main.nk"),
    )
    .unwrap();
    let lib = format!("Packages={}", root.join("pkgs").display());
    let inputs = root.join("pkgs/naktam.lock");
    let flags = [
        "--library",
        lib.as_str(),
        "--inputs",
        inputs.to_str().unwrap(),
    ];
    ok(dir, &[&["freeze"][..], &flags].concat());
    let frozen = read(dir, &[&["graph", "--frozen"][..], &flags].concat());
    assert_eq!(frozen["nodes"].as_array().unwrap().len(), 9);
    assert_eq!(frozen, read(dir, &[&["graph"][..], &flags].concat()));
}

#[test]
fn two_versions_share_a_contract_but_keep_their_own_sibling_imports() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (version, text) in [("v1", "first"), ("v2", "second")] {
        let root = dir.join(version);
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("Private.nk"),
            format!("name = \"{text}\"\n{{ name }}"),
        )
        .unwrap();
        fs::write(
            root.join("Public.nk"),
            r#"!{ Impl = "Private.nk", Shared = "Contract/Api.nk" }
value = Shared.make Impl.name
{ value }"#,
        )
        .unwrap();
    }
    fs::create_dir(dir.join("common")).unwrap();
    fs::write(
        dir.join("common/Api.nk"),
        "make = (name : Text) => { name }\n{ make }",
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ A = "Old/Public.nk", B = "New/Public.nk" }
main = "${A.value.name}/${B.value.name}""#,
    )
    .unwrap();
    let flags = [
        "--library",
        "Old=v1",
        "--library",
        "New=v2",
        "--library",
        "Contract=common",
    ];
    ok(dir, &[&["freeze"][..], &flags].concat());
    let out = run(dir, &[&["eval", "--frozen"][..], &flags].concat());
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("first/second"));
    fails(
        dir,
        &[
            "check",
            "--frozen",
            "--library",
            "New=v1",
            "--library",
            "Old=v2",
            "--library",
            "Contract=common",
        ],
        "Private.nk",
    );
    fails(
        dir,
        &["check", "--library", "Old=v1", "--library", "New=v1"],
        "overlapping library roots",
    );
    fs::rename(dir.join("v2/Private.nk"), dir.join("v2/Hidden.nk")).unwrap();
    let public = dir.join("v2/Public.nk");
    fs::write(
        &public,
        fs::read_to_string(&public)
            .unwrap()
            .replace("Private.nk", "Hidden.nk"),
    )
    .unwrap();
    ok(dir, &[&["check"][..], &flags].concat());
    fails(
        dir,
        &[&["check", "--frozen"][..], &flags].concat(),
        "frozen project mismatch",
    );
}

#[test]
fn public_catalog_module_preserves_the_original_client_construction() {
    let report = read(
        Path::new(ROOT),
        &[
            "diff",
            "examples/downstream/main.nk",
            "examples/downstream/public.nk",
            "--library",
            "Packages=pkgs",
            "--inputs",
            "pkgs/naktam.lock",
            "--all",
            "--json",
        ],
    );
    assert_eq!(report["exports"]["default"]["status"], "unchanged");
    assert_eq!(report["sharing"], serde_json::json!([]));
    assert_eq!(report["details"]["producers"], serde_json::json!([]));
}

#[test]
fn a_relative_import_can_change_target_without_changing_any_module_digest() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Both named libraries are always imported. Only the target of the
    // additional relative path changes when the physical layout is swapped.
    fs::write(
        dir.join("main.nk"),
        r#"!{ A = "First/Value.nk", B = "Second/Value.nk", Pick = "near/Value.nk" }
main = Pick.value"#,
    )
    .unwrap();
    for (path, n) in [("near", 1), ("far", 2)] {
        fs::create_dir(dir.join(path)).unwrap();
        fs::write(
            dir.join(path).join("Value.nk"),
            format!("value = {n}\n{{ value }}"),
        )
        .unwrap();
    }
    let before = ["--library", "First=near", "--library", "Second=far"];
    let after = ["--library", "First=far", "--library", "Second=near"];
    ok(dir, &[&["freeze"][..], &before].concat());
    let out = run(dir, &[&["eval", "--frozen"][..], &before].concat());
    assert_eq!(out.stdout, b"1\n");
    for (from, to) in [("near", "temp"), ("far", "near"), ("temp", "far")] {
        fs::rename(dir.join(from), dir.join(to)).unwrap();
    }
    let out = run(dir, &[&["eval"][..], &after].concat());
    assert_eq!(out.stdout, b"2\n");
    fails(
        dir,
        &[&["eval", "--frozen"][..], &after].concat(),
        "resolved imports changed: project/main.nk",
    );
}

#[test]
fn unimported_pins_do_not_enter_frozen_bindings_or_graphs() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.nk"), "main = pure (Exports [])").unwrap();
    ok(dir, &["freeze"]);
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v2\nextra=store:/nix/store/missing\n",
    )
    .unwrap();
    let graph = read(dir, &["graph", "--frozen"]);
    assert_eq!(graph["inputs"], serde_json::json!({}));
}

#[test]
fn frozen_optional_import_tracks_presence_but_not_unrelated_keys() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.nk"), r#"!{ O = "Std/Object.nk", doc : Maybe (Ref Text) = "manual", raw : Maybe O.StoreRef = "manual" }
main = pure (Exports [])"#).unwrap();
    let lock = dir.join("naktam.lock");
    ok(dir, &["freeze"]);
    fs::write(&lock, "# naktam.lock v2\nextra=store:/nix/store/x\n").unwrap();
    assert_eq!(
        read(dir, &["graph", "--frozen"])["inputs"],
        serde_json::json!({})
    );
    fs::write(&lock, "# naktam.lock v2\nmanual=store:/nix/store/x\n").unwrap();
    fails(dir, &["check", "--frozen"], "object bindings changed");
    ok(dir, &["freeze"]);
    assert_eq!(
        read(dir, &["graph", "--frozen"])["inputs"],
        serde_json::json!({"doc":{"Store":"doc"}})
    );
    fs::remove_file(lock).unwrap();
    fails(dir, &["check", "--frozen"], "object bindings changed");
}
