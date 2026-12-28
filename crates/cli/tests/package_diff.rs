//! Review source locks offline, independently of whether a target type checks.
mod offline;
use offline::{read, run};
use serde_json::json;
use std::{fs, path::Path};

fn package(root: &Path, dir: &str, deps: &str) {
    let path = root.join(dir);
    fs::create_dir_all(&path).unwrap();
    fs::write(
        path.join("naktam.toml"),
        format!("[package]\nname='Example'\nsource='.'\n[dependencies]\n{deps}"),
    )
    .unwrap();
}

fn resolve(root: &Path, dir: &str) {
    let out = run(root, &["package", "resolve", dir]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn one_rewire_can_both_split_and_merge_even_with_equal_digests() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    for dir in ["one", "two"] {
        package(d, dir, "");
        fs::write(d.join(dir).join("Api.nk"), "{ n = 1 }").unwrap();
    }
    for (dir, target) in [("before", "one"), ("after", "two")] {
        package(
            d,
            dir,
            &format!("A={{path='../one'}}\nB={{path='../{target}'}}\nC={{path='../two'}}"),
        );
        resolve(d, dir);
    }
    // Before: A=B, C. After: A, B=C. The canonical ID of C also changes.
    let diff = read(d, &["package", "diff", "before", "after", "--json"]);
    assert_eq!(
        diff,
        json!({
            "changes": [
                {"route":"B", "field":"id", "before":"A", "after":"B"},
                {"route":"C", "field":"id", "before":"C", "after":"B"}
            ],
            "splits": {"A":{"A":"A", "B":"B"}},
            "merges": {"B":{"A":"B", "C":"C"}}
        })
    );
    let text = run(d, &["package", "diff", "before", "after"]);
    assert!(text.status.success());
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(text.contains("split A:\n  A via A\n  B via B"));
    assert!(text.contains("merge B:\n  A via B\n  C via C"));
    // A lexicographically earlier alias alone is not a split or merge.
    package(
        d,
        "after",
        "A={path='../one'}\nB={path='../one'}\nC={path='../two'}\nAA={path='../two'}",
    );
    let stale = run(d, &["package", "diff", "before", "after", "--json"]);
    assert!(!stale.status.success() && stale.stdout.is_empty());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("right package: after"));
    resolve(d, "after");
    let diff = read(d, &["package", "diff", "--json", "after", "before"]);
    assert_eq!(
        diff,
        json!({
            "changes": [
                {"route":"AA", "field":"dependency", "before":{"id":"AA"}, "after":null},
                {"route":"C", "field":"id", "before":"AA", "after":"C"}
            ],
            "splits": {}, "merges": {}
        })
    );
}

#[test]
fn report_each_pin_but_compare_a_shared_instance_once() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    let (old, new) = ("a".repeat(40), "b".repeat(40));
    for (side, rev, public) in [("Old", &old, "[]"), ("New", &new, "['Api.nk']")] {
        let pin = format!("{{ git='https://packages.invalid/lib', rev='{rev}' }}");
        package(d, side, &format!("First={pin}\nSecond={pin}"));
        let cache = d.join(side).join(".naktam/deps").join(rev);
        fs::create_dir_all(cache.join("src")).unwrap();
        fs::write(cache.join("src/Api.nk"), "{ n = 1 }").unwrap();
        fs::write(
            cache.join("naktam.toml"),
            format!("[package]\nname='{side}'\npublic={public}"),
        )
        .unwrap();
        resolve(d, side);
    }
    // Absolute package paths must not select the working directory's graph.
    let left = d.join("Old");
    let right = d.join("New");
    let diff = read(
        Path::new(offline::ROOT),
        &[
            "package",
            "diff",
            left.to_str().unwrap(),
            right.to_str().unwrap(),
            "--json",
        ],
    );
    assert_eq!(
        diff,
        json!({
            "changes": [
                {"route":"First", "field":"rev", "before":old, "after":new},
                {"route":"First", "field":"name", "before":"Old", "after":"New"},
                {"route":"First", "field":"public", "before":[], "after":["Api.nk"]},
                {"route":"Second", "field":"rev", "before":old, "after":new}
            ],
            "splits": {}, "merges": {}
        })
    );
}

#[test]
fn shared_suffixes_have_one_witness_not_one_per_import_path() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    // Two aliases per level give over a billion routes to each leaf, but
    // only 31 distinct pairs to compare. No target or artifact pins needed.
    for side in ["left", "right"] {
        for i in 0..30 {
            let next = i + 1;
            package(
                d,
                &format!("{side}/{i}"),
                &format!("A={{path='../{next}'}}\nB={{path='../{next}'}}"),
            );
        }
        let leaf = format!("{side}/30");
        package(d, &leaf, "");
        fs::write(
            d.join(&leaf).join("Api.nk"),
            format!("{{ value = \"{side}\" }}"),
        )
        .unwrap();
        resolve(d, &format!("{side}/0"));
    }
    let lock = d.join("left/0/naktam.package.lock");
    let original = fs::read(&lock).unwrap();
    let diff = read(d, &["package", "diff", "left/0", "right/0", "--json"]);
    assert_eq!(diff["changes"].as_array().unwrap().len(), 1);
    let change = &diff["changes"][0];
    assert_eq!(change["route"], ["A"; 30].join(":"));
    assert_eq!(change["field"], "digest");
    assert_ne!(change["before"], change["after"]);
    // All 2^30 routes to the leaf are represented by 60 declared edges.
    let route = ["B"; 30].join(":");
    let trace = read(d, &["package", "why", &route, "left/0", "--json"]);
    assert_eq!(trace["id"], change["route"]);
    assert_eq!(trace["digest"], change["before"]);
    assert_eq!(trace["edges"].as_array().unwrap().len(), 60);
    assert_eq!(
        trace["edges"][59],
        json!({"owner":(["A"; 29].join(":")), "alias":"B", "id":trace["id"]})
    );
    assert_eq!(fs::read(&lock).unwrap(), original);
    let same = run(d, &["package", "diff", "left/0", "left/0"]);
    assert_eq!(same.stdout, b"no source dependency changes\n");
}
