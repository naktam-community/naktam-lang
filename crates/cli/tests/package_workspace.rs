//! Local package development, with neither Git nor Nix on PATH.
mod offline;
use offline::{read, run};
use serde_json::json;
use std::{fs, path::Path};

fn write(root: &Path, path: &str, text: &str) {
    let file = root.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(file, text).unwrap();
}

fn reject(root: &Path, args: &[&str], expected: &str) {
    let out = run(root, args);
    let msg = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && out.stdout.is_empty() && msg.contains(expected),
        "{args:?}: {msg}"
    );
}

// A and B have the same package name, export the same module and use the
// same import name. Only A's Data is shared with the direct dependency.
fn fixture(root: &Path) {
    let pin = |id: &str| format!("{{git='https://example.org/lib', rev='{}'}}", id.repeat(40));
    let cache = |id: &str| root.join("app/.naktam/deps").join(id.repeat(40));
    write(
        root,
        "app/naktam.toml",
        &format!(
            "[package]\nname='App'\nsource='.'\n[dependencies]\nA={}\nB={}\nDirect={}\n",
            pin("a"),
            pin("b"),
            pin("c")
        ),
    );
    write(
        root,
        "app/main.nk",
        r#"!{ L = "A/Api.nk", R = "B/Api.nk", D = "Direct/N.nk" }
main = L.n + R.n + D.n"#,
    );
    for (adapter, data, value) in [("a", "c", 1), ("b", "d", 2)] {
        write(
            &cache(adapter),
            "naktam.toml",
            &format!(
                "[package]\nname='Adapter'\npublic=['Api.nk']\n[dependencies]\nData={}\n",
                pin(data)
            ),
        );
        write(
            &cache(adapter),
            "src/Api.nk",
            "!{ D = \"Data/N.nk\" }\n{ n = D.n }",
        );
        write(
            &cache(data),
            "naktam.toml",
            "[package]\nname='Numbers'\npublic=['N.nk']\n",
        );
        write(&cache(data), "src/N.nk", &format!("{{ n = {value} }}"));
    }
    write(
        root,
        "local/naktam.toml",
        "[package]\nname='Numbers'\npublic=['N.nk']\n[dependencies]\nHelper={path='../helper'}\n",
    );
    write(
        root,
        "local/src/N.nk",
        "!{ H = \"Helper/Value.nk\" }\n{ n = H.value }",
    );
    write(
        root,
        "helper/naktam.toml",
        "[package]\nname='Helper'\npublic=['Value.nk']\n",
    );
    write(root, "helper/src/Value.nk", "{ value = 7 }");
    write(root, "dev/work.toml", "[replace]\n'A:Data'='../local'\n");
    let out = run(root, &["package", "resolve", "app"]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn why_traces_one_instance_not_its_namesakes_and_follows_workspace_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(root);
    let app = root.join("app");
    let lock = fs::read(app.join("naktam.package.lock")).unwrap();
    let trace = read(root, &["package", "why", "A:Data", "app", "--json"]);
    assert_eq!(trace, read(&app, &["package", "why", "--json", "Direct"]));
    assert_eq!(trace["id"], "Direct");
    assert_eq!(trace["name"], "Numbers");
    assert_eq!(trace["other_instances"], json!(["B:Data"]));
    assert_eq!(
        trace["edges"],
        json!([
            {"owner":null,"alias":"A","id":"A","rev":"a".repeat(40)},
            {"owner":null,"alias":"Direct","id":"Direct","rev":"c".repeat(40)},
            {"owner":"A","alias":"Data","id":"Direct","rev":"c".repeat(40)}
        ])
    );
    assert!(!trace.to_string().contains("example.org"));
    assert!(!trace.to_string().contains(root.to_str().unwrap()));
    let text = run(&app, &["package", "why", "B:Data"]);
    assert!(text.status.success());
    assert_eq!(
        String::from_utf8(text.stdout).unwrap(),
        format!(
            "B:Data (Numbers)\n  B (Git {})\n  B:Data (Git {})\nalso named Numbers: Direct\n",
            "b".repeat(40),
            "d".repeat(40)
        )
    );

    // Both incoming edges are redirected; the new suffix belongs to Direct
    // and is shared even when selected via the longer A:Data route.
    let local = read(
        &app,
        &[
            "package",
            "why",
            "A:Data:Helper",
            "--workspace",
            "../dev/work.toml",
            "--json",
        ],
    );
    assert_eq!(local["id"], "Direct:Helper");
    assert_eq!(
        local["edges"],
        json!([
            {"owner":null,"alias":"A","id":"A","rev":"a".repeat(40)},
            {"owner":null,"alias":"Direct","id":"Direct","workspace":true},
            {"owner":"A","alias":"Data","id":"Direct","workspace":true},
            {"owner":"Direct","alias":"Helper","id":"Direct:Helper"}
        ])
    );
    for invalid in [
        "Numbers",
        "Data",
        "A:Data:Helper",
        "A:",
        ":A",
        "A::Data",
        "Std",
    ] {
        reject(
            &app,
            &["package", "why", invalid, "--json"],
            "unknown package route",
        );
    }
    for args in [
        &["package", "why", "--json"][..],
        &["package", "why", "A", ".", "."],
        &["package", "why", "A", "--json", "--json"],
    ] {
        reject(&app, args, "usage: naktam package why");
    }
    // Filtering the explanation must not skip validation of other branches.
    write(
        &app,
        &format!(".naktam/deps/{}/src/N.nk", "d".repeat(40)),
        "{ n = 0 }",
    );
    reject(
        &app,
        &["package", "why", "Direct", "--json"],
        "package `B:Data` source changed",
    );
    assert_eq!(fs::read(app.join("naktam.package.lock")).unwrap(), lock);
}

#[test]
fn routes_replace_the_whole_instance_not_the_alias_or_the_name() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(root);
    let app = root.join("app");
    let work = "../dev/work.toml";
    let locked = read(&app, &["package", "graph", "--json"]);
    let lock = fs::read(app.join("naktam.package.lock")).unwrap();
    assert!(run(&app, &["freeze"]).status.success());
    let snapshot = fs::read(app.join("naktam.sources")).unwrap();
    let local = read(&app, &["package", "graph", "--json", "--workspace", work]);
    assert_eq!(local["lock_version"], json!(null));
    assert_eq!(local["replacements"], json!(["Direct"]));
    assert_eq!(local["dependencies"]["Direct"], json!({"id":"Direct"}));
    assert_eq!(
        local["packages"]["A"]["dependencies"]["Data"],
        local["dependencies"]["Direct"]
    );
    assert_eq!(
        local["packages"]["Direct"]["dependencies"]["Helper"]["id"],
        "Direct:Helper"
    );
    assert_eq!(local["packages"]["B"], locked["packages"]["B"]);
    assert_eq!(local["packages"]["B:Data"], locked["packages"]["B:Data"]);
    assert!(!local.to_string().contains(root.to_str().unwrap()));
    let report = read(
        &app,
        &[
            "package",
            "diff",
            ".",
            ".",
            "--left-workspace",
            work,
            "--json",
        ],
    );
    assert_eq!(report["splits"], json!({}));
    assert_eq!(report["merges"], json!({}));
    let changes = report["changes"].as_array().unwrap();
    assert!(changes.contains(
        &json!({"route":"A:Data", "field":"rev", "before":null, "after":"c".repeat(40)})
    ));
    assert!(
        !changes
            .iter()
            .any(|c| c["route"].as_str().unwrap().starts_with('B'))
    );
    let check = run(
        root,
        &["package", "check", "app", "--workspace", "dev/work.toml"],
    );
    assert!(check.status.success(), "{check:?}");
    let workspace = &["eval", "--workspace", work];
    assert_eq!(read(&app, workspace), 16);
    write(root, "helper/src/Value.nk", "{ value = 9 }");
    assert_eq!(read(&app, workspace), 20);
    reject(
        &app,
        &["check", "--frozen", "--workspace", work],
        "frozen project mismatch",
    );
    assert_eq!(fs::read(app.join("naktam.sources")).unwrap(), snapshot);
    assert_eq!(fs::read(app.join("naktam.package.lock")).unwrap(), lock);
    assert_eq!(read(&app, &["package", "graph", "--json"]), locked);
    assert_eq!(read(&app, &["eval", "--frozen"]), 4);
}

#[test]
fn workspace_rejects_ambiguous_or_unverified_edits_and_keeps_visibility() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(root);
    let app = root.join("app");
    let args = &["package", "check", "--workspace", "local.toml"];
    let test = |spec, error| {
        write(&app, "local.toml", spec);
        reject(&app, args, error);
    };
    test("[replace]", "at least one replacement");
    test("[replace]\nNope='../local'", "unknown workspace route");
    test("[replace]\nA='../local'", "expects package `Adapter`");
    test(
        "[replace]\n'A:Data'='../local'\nDirect='../local'",
        "select the same instance",
    );
    write(
        root,
        "adapter/naktam.toml",
        "[package]\nname='Adapter'\nsource='.'\n",
    );
    test(
        "[replace]\nB='../adapter'\n'B:Data'='../local'",
        "unused workspace replacement",
    );
    let valid = "[replace]\nDirect='../local'";
    write(
        root,
        "local/naktam.toml",
        "[package]\nname='Numbers'\npublic=[]\n",
    );
    test(valid, "is private");
    write(
        root,
        "local/naktam.toml",
        "[package]\nname='Numbers'\n[dependencies]\nSelf={path='.'}\n",
    );
    test(valid, "cyclic");
    write(
        root,
        "local/naktam.toml",
        &format!(
            "[package]\nname='Numbers'\n[dependencies]\nNew={{git='https://example.org/lib', rev='{}'}}\n",
            "e".repeat(40)
        ),
    );
    test(valid, "missing `New`");
    assert!(!app.join(".naktam/deps").join("e".repeat(40)).exists());
    // Even the replaced instance must first verify against the approved lock.
    write(
        &app,
        &format!(".naktam/deps/{}/src/N.nk", "c".repeat(40)),
        "{ n = 99 }",
    );
    test(valid, "package `Direct` source changed");
}

#[test]
fn workspace_requires_explicit_read_only_package_use() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    write(root, "main.nk", "main = 42");
    reject(
        root,
        &["eval", "--workspace", "dev.toml"],
        "requires a package entry",
    );
    reject(root, &["check", "--workspace"], "expected --workspace FILE");
    reject(
        root,
        &["check", "--workspace", "a", "--workspace", "b"],
        "duplicate --workspace",
    );
    for cmd in ["lock", "freeze", "add", "build", "native"] {
        reject(
            root,
            &[cmd, "--workspace", "dev.toml"],
            "cannot use --workspace",
        );
    }
    reject(
        root,
        &["package", "resolve", "--workspace", "dev.toml"],
        "usage:",
    );
    let lib = format!("Other={}", offline::ROOT);
    reject(
        root,
        &["check", "--library", &lib, "--workspace", "dev.toml"],
        "cannot combine",
    );
}
