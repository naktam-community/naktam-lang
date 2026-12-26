mod offline;
use std::{fs, process::Output};

fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn reject(output: Output, message: &str) {
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains(message),
        "{error}"
    );
}

#[test]
fn symbolic_sources_share_inputs_but_never_escape_to_store_or_snapshot() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"!{ O = "Std/Object.nk",
        tool : O.ProducerRef = "nix:github:org/repo#thing",
        headers : O.StoreRef = "nix:nixpkgs#zlib^dev",
        again : O.StoreRef = "nix:nixpkgs#zlib^dev",
        text : Ref Text = "store:/nix/store/data",
        other : O.StoreRef = "drv:/nix/store/a.drv^lib" }
        main = pure { tool, headers, again, text, other }"#;
    fs::write(dir.join("main.nk"), source).unwrap();
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 4);
    assert_eq!(graph["outputs"]["headers"]["Selected"]["name"], "dev");
    assert_eq!(graph["outputs"]["again"], graph["outputs"]["headers"]);
    assert_eq!(graph["outputs"]["other"]["Selected"]["name"], "lib");
    assert_eq!(graph["outputs"]["text"]["Store"], "text");
    for cmd in ["add", "build", "freeze"] {
        reject(offline::run(dir, &[cmd]), "naktam lock");
    }
    success(offline::run(
        dir,
        &[
            "check",
            "main.nk",
            "tool",
            "headers=drv:/nix/store/z.drv^dev",
            "text=store:/nix/store/foo",
            "other=store:/nix/store/bar",
        ],
    ));
    assert!(!dir.join("naktam.lock").exists());
    assert!(!dir.join("naktam.sources").exists());
    success(offline::run(
        std::path::Path::new(offline::ROOT),
        &["inspect", "examples/external"],
    ));
}

#[test]
fn banner_reads_the_greeting_at_build_time() {
    let root = std::path::Path::new(offline::ROOT);
    let path = offline::read(
        root,
        &[
            "why",
            "examples/external/banner.nk",
            "default",
            "input:hello",
            "--json",
        ],
    );
    assert_eq!(path["status"], "transitive");
    assert_eq!(path["paths"][0][0]["dependency"], "original");
    assert_eq!(path["paths"][0][1]["dependency"], "input:hello");
}

#[test]
fn split_zlib_forwards_only_declared_outputs() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let library = format!("Packages={}/pkgs", offline::ROOT);
    let source = include_str!("../../../examples/external/zlib.nk");
    let file = dir.join("main.nk");
    fs::write(&file, source).unwrap();
    let graph = offline::read(dir, &["graph", "--library", &library]);
    assert!(graph["nodes"].as_array().unwrap().is_empty());
    for (export, output) in [("headers", "dev"), ("default", "out")] {
        let selected = &graph["outputs"][export]["Selected"];
        assert_eq!(selected["drv"]["Input"], "zlib");
        assert_eq!(selected["name"], output);
    }
    fs::write(&file, source.replace(r#"["dev", "out"]"#, r#"["out"]"#)).unwrap();
    reject(
        offline::run(dir, &["check", "--library", &library]),
        r#"Requires ["dev", "out"] ["out"]"#,
    );
}

#[test]
fn malformed_sources_and_wrong_types_fail_before_resolution() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for key in [
        "nix:#x",
        "nix:pkg#",
        "nix:--help#pkg",
        "nix:p#x^",
        "nix:p#x^a^b",
        "nix:p#x^../lib",
        "drv:bad",
        "store:/tmp/file",
        "nix:p#x^dev",
    ] {
        fs::write(
            dir.join("main.nk"),
            format!(
                r#"!{{ O = "Std/Object.nk", x : O.ProducerRef = "{key}" }} main = pure {{ x }}"#
            ),
        )
        .unwrap();
        let output = offline::run(dir, &["lock"]);
        assert!(
            !output.status.success()
                && !String::from_utf8_lossy(&output.stderr).contains("failed to run nix"),
            "{key}"
        );
    }
}

#[cfg(unix)]
#[test]
fn discovery_pins_once_validates_and_preserves_unrelated_bindings() {
    use std::{os::unix::fs::PermissionsExt, process::Command};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let sub = dir.join("consumer");
    fs::create_dir(&sub).unwrap();
    let file = sub.join("main.nk");
    let lock = sub.join("naktam.lock");
    let log = dir.join("calls");
    let source = r#"!{ O = "Std/Object.nk",
       tool : O.ProducerRef = "nix:../project#pkg",
       head : O.StoreRef = "nix:../project#pkg^dev",
       file : Ref Text = "file" } main = pure { tool, head, file }"#;
    fs::write(&file, source).unwrap();
    fs::write(&lock, "# naktam.lock v2\nfile=store:/nix/store/file\n").unwrap();
    let nix = dir.join("nix");
    fs::write(
        &nix,
        r#"#!/bin/sh
set -eu
echo "$*" >> "$LOG"
for last do :; done
name=00000000000000000000000000000000-pkg.drv
case "$1" in
  flake) test "$PWD" = "$SUB" && test "$last" = ../project || exit 1
         echo '{"url":"github:org/repo/locked"}';;
  eval) test "$last" = 'github:org/repo/locked#pkg'
        echo "/nix/store/$name";;
  derivation) echo "{\"derivations\":{\"$name\":{\"outputs\":{\"out\":{},\"dev\":{}}}}}";;
  *) exit 1;;
esac
"#,
    )
    .unwrap();
    fs::set_permissions(&nix, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .args(args)
            .current_dir(dir)
            .env("PATH", dir)
            .env("SUB", &sub)
            .env("LOG", &log)
            .output()
            .unwrap()
    };
    success(run(&["lock", "consumer"]));
    assert_eq!(fs::read_to_string(&log).unwrap().lines().count(), 3);
    let pins = fs::read_to_string(&lock).unwrap();
    assert!(pins.contains("file=store:/nix/store/file\n"));
    assert!(pins.contains("github:org/repo/locked"));
    success(offline::run(&sub, &["freeze"]));
    success(offline::run(&sub, &["check", "--frozen"]));
    success(run(&["lock", "consumer"]));
    assert_eq!(
        fs::read_to_string(&log)
            .unwrap()
            .matches("flake metadata")
            .count(),
        1
    );
    success(run(&["lock", "--update", "consumer"]));
    assert_eq!(
        fs::read_to_string(&log)
            .unwrap()
            .matches("flake metadata")
            .count(),
        2
    );
    fs::write(&file, source.replace("^dev", "^missing")).unwrap();
    reject(offline::run(&sub, &["build"]), "naktam lock");
    reject(run(&["lock", "consumer"]), "missing output");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pins);
    assert!(!dir.join("naktam.lock").exists());
}
