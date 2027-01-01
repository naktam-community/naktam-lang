//! Offline preservation matrix. cargo xtask unified registers the same entries.
mod offline;
use offline::{ROOT, read, run};
use serde_json::json;
use std::{fs, path::Path};

#[test]
fn downstream_plan_is_checked_and_only_demands_the_selected_product() {
    let args = ["--library", "Packages=pkgs", "--inputs", "pkgs/naktam.lock"];
    let graph = read(
        Path::new(ROOT),
        &[&["graph", "examples/downstream/main.nk"][..], &args].concat(),
    );
    let nodes = graph["nodes"].as_array().unwrap();
    assert_eq!(nodes.len(), 9);
    assert_eq!(graph["outputs"].as_object().unwrap().len(), 1);
    let temp = tempfile::tempdir().unwrap();
    let file = temp.path().join("bad.nk");
    let src = include_str!("../../../examples/downstream/main.nk");
    fs::write(
        &file,
        src.replace("defaults { zlib }", "defaults { zlib = Catalog.libogg }"),
    )
    .unwrap();
    let output = run(
        Path::new(ROOT),
        &[&["check", file.to_str().unwrap()][..], &args].concat(),
    );
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains("Type mismatch"),
        "{error}"
    );
}

#[test]
fn independent_package_preserves_every_existing_export_and_sharing() {
    let report = read(
        Path::new(ROOT),
        &[
            "diff",
            "pkgs",
            "tests/composition/extra.nk",
            "--right-library",
            "Packages=pkgs",
            "--right-inputs",
            "pkgs/naktam.lock",
            "--json",
        ],
    );
    assert_eq!(report["inputs"], json!({}));
    assert_eq!(report["sharing"], json!([]));
    let exports = report["exports"].as_object().unwrap();
    assert_eq!(exports.len(), 17);
    assert_eq!(exports["about"]["status"], "added");
    for (key, change) in exports {
        if key != "about" {
            assert_eq!(change["status"], "unchanged", "{key}: {change}");
        }
    }
}

#[test]
fn selecting_another_output_changes_only_the_reader_and_its_consumers() {
    let dir = Path::new(ROOT).join("tests/composition");
    let pins = "../../pkgs/naktam.lock";
    let diff = |entry| read(&dir, &["diff", "dev.nk", entry, "--inputs", pins, "--json"]);
    // This control must really change graph numbering, not just source order.
    let graph = |entry| read(&dir, &["graph", entry, "--inputs", pins]);
    assert_ne!(
        graph("dev.nk")["outputs"]["pair"],
        graph("reordered.nk")["outputs"]["pair"]
    );
    let same = diff("dev.nk");
    assert_eq!(same, diff("reordered.nk"));
    let temp = tempfile::tempdir().unwrap();
    fs::copy(dir.join("Select.nk"), temp.path().join("Select.nk")).unwrap();
    let formatted = temp.path().join("main.nk");
    let src = fs::read_to_string(dir.join("dev.nk")).unwrap();
    fs::write(
        &formatted,
        format!(
            "-- Only whitespace and comments differ.\n{}",
            src.replace(";\n", ";\n\n")
        ),
    )
    .unwrap();
    assert_eq!(same, diff(formatted.to_str().unwrap()));
    assert_eq!(same["sharing"], json!([]));
    assert!(
        same["exports"]
            .as_object()
            .unwrap()
            .values()
            .all(|v| v["status"] == "unchanged")
    );
    let changed = diff("out.nk");
    let e = &changed["exports"];
    assert_eq!(e["pair"]["status"], "unchanged");
    assert_eq!(e["other"]["status"], "unchanged");
    assert_eq!(e["first"]["status"], "directly_changed");
    assert_eq!(
        e["first"]["difference"],
        json!({"field":"args[0]","before":"Drv^dev","after":"Drv^out"})
    );
    assert_eq!(e["default"]["status"], "transitively_affected");
    assert_eq!(e["default"]["path"], json!(["first"]));
    for (entry, expected) in [("dev.nk", "Drv^dev"), ("out.nk", "Drv^out")] {
        let why = read(
            &dir,
            &["why", entry, "default", "pair", "--inputs", pins, "--json"],
        );
        assert_eq!(why["status"], "transitive");
        assert_eq!(why["paths"][0][0]["dependency"], "first");
        assert_eq!(why["paths"][0][1]["uses"][0]["reference"], expected);
    }
}
