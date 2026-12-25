//! Both entries use Modules.project, including the same persist/load boundary.
mod offline;
use offline::{ROOT, read, run};
use serde_json::json;
use std::{fs, path::Path};

#[test]
fn a_known_list_links_statically_but_discovery_stops_at_the_persisted_index() {
    let tmp = tempfile::tempdir().unwrap();
    let manifest = tmp.path().join("inputs.lock");
    fs::write(
        &manifest,
        "# naktam.lock v2
cc=store:/nix/store/cc
sources=store:/nix/store/src
modules=store:/nix/store/missing
",
    )
    .unwrap();
    let pins = manifest.to_str().unwrap();
    let dir = Path::new(ROOT).join("examples/modules");
    let graph = |entry| read(&dir, &["graph", entry, "--inputs", pins]);
    let known = graph("static.nk");
    assert!(known.get("generator").is_none() && known.get("deferred").is_none());
    assert_eq!(known["nodes"].as_array().unwrap().len(), 5);
    let exports = known["outputs"].as_object().unwrap();
    assert_eq!(exports.len(), 5);
    let args = &known["nodes"][exports["default"]["Node"].as_u64().unwrap() as usize]["args"];
    for (i, key) in ["object-A", "object-B", "object-C"].iter().enumerate() {
        assert_eq!(args[i + 3][0]["Output"], exports[*key]);
    }
    let discovered = graph("main.nk");
    assert_eq!(discovered["nodes"].as_array().unwrap().len(), 1);
    assert_eq!(exports["index"]["Selected"]["name"], "out");
    assert_eq!(
        discovered["deferred"]["ReadBytes"]["Selected"]["name"],
        "out"
    );
    assert_eq!(
        discovered["deferred"]["ReadBytes"]["Selected"]["drv"]["Node"],
        0
    );
    assert!(discovered["generator"].is_object());
    assert_eq!(discovered["outputs"], json!({}));

    let diff = read(
        &dir,
        &["diff", "static.nk", "main.nk", "--inputs", pins, "--json"],
    );
    // Both projects receive the same lock. Only discovery imports `modules`.
    assert!(known["inputs"].get("modules").is_none());
    assert_eq!(diff["inputs"].as_object().unwrap().len(), 1);
    assert_eq!(diff["inputs"]["modules"]["status"], "added");
    assert_eq!(diff["deferred"]["exports"], "unresolved");
    assert_eq!(diff["exports"].as_object().unwrap().len(), exports.len());
    for key in exports.keys() {
        assert_eq!(diff["exports"][key]["status"], "unresolved");
    }
    let why = |entry| {
        [
            "why",
            entry,
            "default",
            "input:modules",
            "--all",
            "--inputs",
            pins,
            "--json",
        ]
    };
    let absent = run(&dir, &why("static.nk"));
    assert!(!absent.status.success());
    assert!(String::from_utf8_lossy(&absent.stderr).contains("unknown input `modules`"));
    let pending = read(&dir, &why("main.nk"));
    assert_eq!(pending["status"], "unresolved");
    assert_eq!(pending["paths"], json!([]));
    // Require the path through the actual read frontier, not a particular path order.
    assert!(
        pending["generator_paths"]
            .as_array()
            .unwrap()
            .iter()
            .any(|path| path[0]["uses"][0]["field"] == "readBytes"
                && path[1]["dependency"] == "input:modules")
    );
}
