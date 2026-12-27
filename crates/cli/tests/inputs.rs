mod offline;

use offline::{read, run};
use serde_json::json;
use std::fs;

#[test]
fn offline_discovery_lists_one_level_without_loading_the_program() {
    assert_eq!(
        read(
            std::path::Path::new(offline::ROOT),
            &["inputs", "tools", "--entry", "examples/providers", "--json"]
        ),
        json!(["bash", "hello"])
    );
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        r#"[package]
name = "Demo"
[targets]
default = "Main.nk"
[inputs.tools]
type = "manifest"
path = "tools.lock"
prefix = "suite"
[inputs.plugins]
from = "tools"
prefix = "plugins"
[inputs.unused]
type = "manifest"
path = "absent.lock"
"#,
    )
    .unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.nk"), "incomplete = ").unwrap();
    fs::write(
        dir.join("tools.lock"),
        concat!(
            "# naktam.lock v2\n",
            "suite.plugins.find-all=drv:/nix/store/find.drv\n",
            "suite.plugins.parsers.rust=drv:/nix/store/parser.drv\n",
            "suite.plugins.parsers.lua=drv:/nix/store/parser2.drv\n",
            "suite.plugins-other=store:/nix/store/other\n",
            "unrelated=store:/nix/store/unrelated\n"
        ),
    )
    .unwrap();
    assert_eq!(
        read(dir, &["inputs", "--json"]),
        json!(["plugins", "tools", "unused"])
    );
    assert_eq!(
        read(dir, &["inputs", "plugins", "--json"]),
        json!(["find-all", "parsers"])
    );
    assert_eq!(
        read(
            dir,
            &[
                "inputs",
                "--entry",
                "Demo:default",
                "tools.plugins.parsers",
                "--search",
                "RuS",
                "--json"
            ]
        ),
        json!(["rust"])
    );
    assert_eq!(
        run(dir, &["inputs", "plugins.parsers"]).stdout,
        b"lua\nrust\n"
    );
    for args in [
        vec!["--refresh"],
        vec!["plugins", "--refresh"],
        vec!["plugins..bad"],
        vec!["plugins", "--search"],
        vec!["unknown"],
    ] {
        let out = run(dir, &[&["inputs"][..], &args].concat());
        assert!(!out.status.success() && out.stdout.is_empty(), "{args:?}");
    }
    assert!(!dir.join(".naktam").exists());
    assert!(!dir.join("src/naktam.lock").exists());
}

#[cfg(unix)]
#[test]
fn refresh_is_explicit_pinned_scoped_and_atomic() {
    use std::{os::unix::fs::PermissionsExt, process::Command};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("naktam.toml"), "[package]\nname='App'\nsource='.'\n[inputs.tools]\ntype='flake'\nurl='registry'\n[inputs.plugins]\nfrom='tools'\nprefix='suite.plugins'\n").unwrap();
    let lock = concat!(
        "# naktam.lock v5\n",
        r#"[{"url":"pinned","flakes":["registry"]},{"input":"tools","source":{"type":"flake","url":"registry"}}]"#,
        "\ninput:tools#editor^out=drv:/nix/store/editor.drv^out\n"
    );
    fs::write(dir.join("naktam.lock"), lock).unwrap();
    assert_eq!(read(dir, &["inputs", "tools", "--json"]), json!(["editor"]));
    let nix = dir.join("nix");
    fs::write(
        &nix,
        r#"#!/bin/sh
set -eu
case "$1" in
 config) echo x86_64-linux;;
 eval) for last do :; done
       test "$last" = 'pinned#.'
       case "$*" in *'"suite"."plugins"'*'allow-import-from-derivation false'*) ;; *) exit 1;; esac
       echo '["rust-tool","rust-tool","lua","bad.name","bad#name"]';;
 *) exit 1;;
esac
"#,
    )
    .unwrap();
    fs::set_permissions(&nix, fs::Permissions::from_mode(0o755)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .args(["inputs", "plugins", "--refresh", "--search", "rust"])
        .env("PATH", dir)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"rust-tool\n");
    fs::remove_file(&nix).unwrap();
    assert!(
        !run(dir, &["inputs", "plugins", "--refresh"])
            .status
            .success()
    );
    assert_eq!(
        read(dir, &["inputs", "tools.suite.plugins", "--json"]),
        json!(["lua", "rust-tool"])
    );
    assert_eq!(
        read(dir, &["inputs", "plugins", "--json"]),
        json!(["lua", "rust-tool"])
    );
    assert_eq!(read(dir, &["inputs", "plugins.sub", "--json"]), json!([]));
    assert_eq!(fs::read_to_string(dir.join("naktam.lock")).unwrap(), lock);
    fs::write(dir.join("naktam.lock"), lock.replace("pinned", "next")).unwrap();
    assert_eq!(read(dir, &["inputs", "plugins", "--json"]), json!([]));
}
