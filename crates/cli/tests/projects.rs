//! Symbolic counterpart of cargo xtask projects. No registration or realization.
mod offline;
use offline::{ROOT, read, run};
use serde_json::{Value, json};
use std::{fs, path::Path};

const PINS: &str = include_str!("../../../pkgs/naktam.lock");
const SELECTED: &str = "zHeaders=drv:/nix/store/z.drv^dev\nzShared=drv:/nix/store/z.drv^out\n";

fn copy(dir: &Path, from: &str, files: &[&str]) {
    fs::create_dir_all(dir).unwrap();
    for name in files {
        fs::copy(Path::new(ROOT).join(from).join(name), dir.join(name)).unwrap();
    }
}

#[test]
fn source_composition_shares_the_provider_and_tracks_an_upgrade() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    copy(
        dir,
        "examples/projects/application",
        &["Application.nk", "source.nk"],
    );
    let src = fs::read_to_string(dir.join("source.nk")).unwrap();
    fs::write(
        dir.join("custom.nk"),
        src.replace("Compression.standard", "Compression.custom"),
    )
    .unwrap();
    let packages = format!("Packages={ROOT}/pkgs");
    let compression = format!("Compression={ROOT}/examples/projects/compression");
    let graphics = format!("Graphics={ROOT}/examples/projects/graphics");
    fs::write(dir.join("naktam.lock"), PINS).unwrap();
    let run = |args: &[&str]| {
        read(
            dir,
            &[
                args,
                &[
                    "--library",
                    &packages,
                    "--library",
                    &compression,
                    "--library",
                    &graphics,
                ],
            ]
            .concat(),
        )
    };
    let graph = run(&["graph", "source.nk"]);
    let nodes = graph["nodes"].as_array().unwrap();
    assert_eq!(nodes.len(), 11);
    let exports = &graph["outputs"];
    assert_eq!(exports["zHeaders"], exports["zShared"]);
    assert_eq!(exports["zShared"]["Selected"]["name"], "out");
    let index = exports["zShared"]["Selected"]["drv"]["Node"]
        .as_u64()
        .unwrap() as usize;
    assert!(nodes[index]["name"].as_str().unwrap().starts_with("zlib-"));

    let diff = run(&["diff", "source.nk", "custom.nk", "--json"]);
    assert_eq!(diff["inputs"], json!({}));
    assert_eq!(diff["sharing"], json!([]));
    for key in ["zHeaders", "zShared"] {
        assert_eq!(diff["exports"][key]["status"], "directly_changed");
        assert_eq!(diff["exports"][key]["difference"]["after"], "\"-O2\"");
    }
    for key in ["png", "default"] {
        assert_eq!(diff["exports"][key]["status"], "transitively_affected");
    }
}

#[test]
fn forwarding_native_outputs_builds_nothing_and_drops_unrelated_pins() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    copy(
        dir,
        "examples/projects/compression",
        &["Provider.nk", "main.nk", "select.nk"],
    );
    let packages = format!("Packages={ROOT}/pkgs");
    let graph = |entry| read(dir, &["graph", entry, "--library", &packages]);
    let pins = format!("{PINS}unused=drv:/nix/store/unrelated.drv\n");
    fs::write(dir.join("naktam.lock"), &pins).unwrap();
    let producer = graph("main.nk");
    assert_eq!(producer["nodes"].as_array().unwrap().len(), 7);
    let mut outputs = producer["outputs"].as_object().unwrap().clone();
    assert!(outputs.remove("zlib").unwrap()["Node"].is_number());
    assert_eq!(outputs.len(), 11);
    assert!(!outputs.contains_key("unused"));
    fs::write(
        dir.join("naktam.lock"),
        format!("{pins}zlib=drv:/nix/store/z.drv\n"),
    )
    .unwrap();
    let selected = graph("select.nk");
    assert_eq!(selected["nodes"], json!([]));
    for key in ["zHeaders", "zShared"] {
        outputs.insert(
            key.into(),
            json!({"Selected":{"drv":{"Input":"zlib"}, "name":"out"}}),
        );
    }
    assert_eq!(selected["outputs"], Value::Object(outputs));
}

#[test]
fn graphics_needs_no_zlib_recipe_and_retains_output_context() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    copy(
        dir,
        "examples/projects/graphics",
        &["Graphics.nk", "main.nk", "split.nk", "stores.nk"],
    );
    let packages = dir.join("pkgs");
    fs::create_dir(&packages).unwrap();
    for file in fs::read_dir(Path::new(ROOT).join("pkgs")).unwrap() {
        let file = file.unwrap();
        if file.file_name() != "ZlibRecipe.nk" && file.path().extension().is_some_and(|e| e == "nk")
        {
            fs::copy(file.path(), packages.join(file.file_name())).unwrap();
        }
    }
    for (name, extra) in [
        ("producer", "zlib=drv:/nix/store/z.drv\n"),
        ("selected", SELECTED),
        (
            "direct",
            "zHeaders=store:/nix/store/dev\nzShared=store:/nix/store/lib\n",
        ),
    ] {
        fs::write(dir.join(name), format!("{PINS}{extra}")).unwrap();
    }
    let single = read(
        dir,
        &[
            "graph",
            "main.nk",
            "--library",
            "Packages=pkgs",
            "--inputs",
            "producer",
        ],
    );
    for key in ["zHeaders", "zShared"] {
        assert_eq!(
            single["outputs"][key],
            json!({"Selected":{"drv":{"Input":"zlib"}, "name":"out"}})
        );
    }
    let diff = |right| {
        read(
            dir,
            &[
                "diff",
                "split.nk",
                "stores.nk",
                "--json",
                "--library",
                "Packages=pkgs",
                "--left-inputs",
                "producer",
                "--right-inputs",
                right,
            ],
        )
    };
    let selected = diff("selected");
    assert_eq!(selected["sharing"], json!([]));
    for key in ["compiler", "png", "zHeaders", "zShared"] {
        assert_eq!(selected["exports"][key]["status"], "unchanged");
    }
    let direct = diff("direct");
    let exports = &direct["exports"];
    assert_eq!(exports["compiler"]["status"], "unchanged");
    assert_eq!(exports["png"]["status"], "directly_changed");
    for (key, before) in [("zHeaders", "Drv^dev"), ("zShared", "Drv^out")] {
        assert_eq!(exports[key]["difference"]["before"], before);
        assert_eq!(exports[key]["difference"]["after"], "Store");
    }
}

#[test]
fn application_checks_with_only_the_contracts_and_rejects_swapped_views() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    copy(
        dir,
        "examples/projects/application",
        &["main.nk", "Application.nk"],
    );
    copy(
        &dir.join("api"),
        "pkgs",
        &[
            "Bootstrap.nk",
            "Linux.nk",
            "Product.nk",
            "PngInterface.nk",
            "ZlibInterface.nk",
        ],
    );
    fs::write(dir.join("naktam.lock"), format!("# naktam.lock v2\ncompiler=drv:/nix/store/compiler.drv\npng=drv:/nix/store/png.drv\n{SELECTED}")).unwrap();
    let graph = read(dir, &["graph", "main.nk", "--library", "Packages=api"]);
    assert_eq!(graph["nodes"].as_array().unwrap().len(), 2);
    assert_eq!(graph["nodes"][1]["name"], "png-client");
    for key in ["png", "zHeaders", "zShared"] {
        assert_eq!(graph["outputs"][key], graph["inputs"][key]);
    }
    let source = fs::read_to_string(dir.join("main.nk")).unwrap();
    fs::write(
        dir.join("bad.nk"),
        source.replace("Z.headerField", "Z.sharedField"),
    )
    .unwrap();
    let result = run(dir, &["check", "bad.nk", "--library", "Packages=api"]);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(
        !result.status.success() && error.contains("Headers") && error.contains("Shared"),
        "{error}"
    );
}
