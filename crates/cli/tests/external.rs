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
        "git:https://example.org/repo#main/plugin",
        "git:ssh://example.org/repo#0123456789012345678901234567890123456789/plugin",
        "git:https://example.org/repo#0123456789012345678901234567890123456789/../plugin",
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
  eval) test "$last" = 'github:org/repo/locked#pkg' || test "$last" = 'github:org/repo/locked#new'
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
    fs::write(&file, source.replace("#pkg", "#new")).unwrap();
    success(run(&["lock", "consumer"]));
    assert_eq!(
        fs::read_to_string(&log)
            .unwrap()
            .matches("flake metadata")
            .count(),
        2
    );
}

#[cfg(unix)]
#[test]
fn batch_by_pinned_url_and_keep_each_output_selection() {
    use std::{os::unix::fs::PermissionsExt, process::Command};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let lock = dir.join("naktam.lock");
    fs::write(
        dir.join("main.nk"),
        r#"!{ O = "Std/Object.nk",
        a : O.ProducerRef = "nix:tools#editor",
        b : O.StoreRef = "nix:alias#editor^dev",
        c : O.StoreRef = "nix:tools#plugins.some-name^out",
        d : O.StoreRef = "nix:other#editor^out",
        e : O.StoreRef = "nix:tools#.editor^out" }
        main = pure { a, b, c, d, e }"#,
    )
    .unwrap();
    let nix = dir.join("nix");
    fs::write(&nix, r#"#!/bin/sh
set -eu
for last do :; done
echo "$1 $2 $last" >> calls
x=00000000000000000000000000000000-editor.drv
y=00000000000000000000000000000000-plugin.drv
case "$1 $2" in
  'flake metadata')
    case "$last" in
      tools|alias) echo '{"url":"github:org/tools/pinned"}';;
      other) echo '{"url":"github:org/other/pinned"}';;
    esac;;
  'config show') test "$last" = system; echo aarch64-linux;;
  'eval --json')
    test "$last" = 'github:org/tools/pinned#.'
    case "$*" in
      *'packages."aarch64-linux"'*'p."editor"'*'p."plugins"."some-name"'*'--no-write-lock-file --option allow-import-from-derivation false'*) ;;
      *) exit 1;;
    esac
    case "$MODE" in
      short) echo '[]';;
      changed) echo "[\"/nix/store/$y\",\"/nix/store/$x\"]";;
      *) echo "[\"/nix/store/$x\",\"/nix/store/$y\"]";;
    esac;;
  'eval --raw')
    case "$last" in
      'github:org/other/pinned#editor'|'github:org/tools/pinned#.editor') echo "/nix/store/$y";;
      *) exit 1;;
    esac;;
  'derivation show') echo "{\"derivations\":{\"$x\":{\"outputs\":{\"dev\":{}}},\"$y\":{\"outputs\":{\"out\":{}}}}}";;
  *) exit 1;;
esac
"#).unwrap();
    fs::set_permissions(&nix, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |mode: &str| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .args(["lock", ".", "--timings"])
            .current_dir(dir)
            .env("PATH", dir)
            .env("MODE", mode)
            .output()
            .unwrap()
    };
    let result = run("ok");
    let report = String::from_utf8_lossy(&result.stderr).into_owned();
    assert!(success(result).is_empty());
    assert!(
        report.contains("2 flakes, 4 targets, 3 nix eval calls"),
        "{report}"
    );
    let calls = fs::read_to_string(dir.join("calls")).unwrap();
    assert_eq!(calls.matches("eval --json").count(), 1);
    assert_eq!(calls.matches("eval --raw").count(), 2);
    let pins = fs::read_to_string(&lock).unwrap();
    for (key, end) in [
        ("tools#editor", "-editor.drv"),
        ("alias#editor^dev", "-editor.drv^dev"),
        ("tools#plugins.some-name^out", "-plugin.drv^out"),
        ("other#editor^out", "-plugin.drv^out"),
    ] {
        assert!(
            pins.lines()
                .any(|l| l.starts_with(&format!("nix:{key}=drv:")) && l.ends_with(end)),
            "{pins}"
        );
    }
    reject(run("short"), "expected 2 derivation paths");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pins);
    reject(run("changed"), "identity of");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pins);
}

#[cfg(unix)]
#[test]
fn locked_sync_only_restores_missing_roots_and_never_refreshes_pins() {
    use std::{os::unix::fs::PermissionsExt, process::Command};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let lock = dir.join("naktam.lock");
    fs::write(
        dir.join("main.nk"),
        r#"!{ O = "Std/Object.nk",
        a : O.StoreRef = "nix:tools#a^dev",
        b : O.ProducerRef = "nix:tools#b" }
        main = pure { a, b }"#,
    )
    .unwrap();
    let pins = concat!(
        "# naktam.lock v4\n",
        r#"{"nix:tools#a^dev":"github:org/tools/pinned","nix:tools#b":"github:org/tools/pinned"}"#,
        "\n",
        "nix:tools#a^dev=drv:/nix/store/00000000000000000000000000000000-a.drv^dev\n",
        "nix:tools#b=drv:/nix/store/00000000000000000000000000000000-b.drv\n",
        "sibling=store:/nix/store/unrelated\n",
    );
    fs::write(&lock, pins).unwrap();
    for (bin, script) in [
        (
            "nix-store",
            r#"#!/bin/sh
set -eu
test "$1 $2" = '--check-validity --print-invalid'
test $# = 4
if test "$MODE" != warm; then echo "$3"; fi
"#,
        ),
        (
            "nix",
            r#"#!/bin/sh
set -eu
for last do :; done
echo "$1 $2 $last" >> calls
a=00000000000000000000000000000000-a.drv
b=00000000000000000000000000000000-b.drv
case "$1 $2" in
  'eval --raw')
    test "$last" = 'github:org/tools/pinned#a'
    if test "$MODE" = drift; then echo "/nix/store/$b"; else echo "/nix/store/$a"; fi;;
  'derivation show')
    test "$3" = --offline
    echo "{\"derivations\":{\"$a\":{\"outputs\":{\"dev\":{}}},\"$b\":{\"outputs\":{\"out\":{}}}}}";;
  *) exit 1;;
esac
"#,
        ),
    ] {
        let path = dir.join(bin);
        fs::write(&path, script).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let run = |mode: &str, flag: &str| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .args(["sync", flag])
            .current_dir(dir)
            .env("PATH", dir)
            .env("MODE", mode)
            .output()
            .unwrap()
    };
    reject(run("cold", "--offline"), "missing local inputs");
    assert!(!dir.join("calls").exists());
    success(run("warm", "--locked"));
    success(run("cold", "--locked"));
    let log = fs::read_to_string(dir.join("calls")).unwrap();
    assert_eq!(log.matches("eval").count(), 1);
    reject(run("drift", "--locked"), "restored identity");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pins);
    fs::write(
        &lock,
        format!("# naktam.lock v2\n{}", pins.splitn(3, '\n').last().unwrap()),
    )
    .unwrap();
    reject(run("cold", "--locked"), "no pinned provider");
}

#[test]
fn named_providers_share_the_same_symbolic_contract_offline() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let file = dir.join("src/Main.nk");
    let source = r#"!{ O = "Std/Object.nk",
        cc : O.ProducerRef = "input:tools#cc",
        headers : O.StoreRef = "input:tools#cc^dev",
        again : O.StoreRef = "input:tools#cc^dev",
        plugin : O.StoreRef = "input:theme" }
        main = pure { cc, headers, again, plugin }"#;
    fs::write(&file, source).unwrap();
    let manifest = dir.join("naktam.toml");
    let package = r#"[package]
name = "Demo"
[targets]
default = "Main.nk"
[inputs.theme]
type = "git"
url = "https://code.example.org/team/theme.git"
rev = "0123456789012345678901234567890123456789"
[inputs.unused]
type = "manifest"
path = "missing.lock"
[inputs.tools]
"#;
    let using = |provider: &str| fs::write(&manifest, format!("{package}{provider}\n")).unwrap();
    using("type = 'flake'\nurl = 'git+https://example.org/tools?ref=release'");
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 3);
    assert_eq!(graph["outputs"]["headers"]["Selected"]["name"], "dev");
    assert_eq!(graph["outputs"]["again"], graph["outputs"]["headers"]);
    assert_eq!(graph["outputs"]["plugin"]["Store"], "plugin");
    using("type = 'manifest'\npath = 'tools.lock'");
    fs::write(
        dir.join("tools.lock"),
        "# naktam.lock v2\ncc=drv:/nix/store/cc.drv\nother=store:/nix/store/not-imported\n",
    )
    .unwrap();
    assert_eq!(offline::read(dir, &["graph"]), graph);
    reject(offline::run(dir, &["freeze"]), "unresolved external input");
    fs::remove_file(dir.join("tools.lock")).unwrap();
    success(offline::run(
        dir,
        &[
            "check",
            ".",
            "cc",
            "headers=drv:/nix/store/cc.drv^dev",
            "plugin=store:/nix/store/tree",
        ],
    ));
    assert!(!dir.join("src/naktam.lock").exists());
}

#[test]
fn provider_defaults_apply_to_module_members_and_typed_requests_offline() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let using = |provider: &str| {
        fs::write(
            dir.join("naktam.toml"),
            format!("[package]\nname='Demo'\nsource='.'\n[inputs.plugins]\n{provider}\nprefix='tools.editor-plugins'\noutput='out'\n"),
        ).unwrap();
    };
    fs::write(
        dir.join("Editing.nk"),
        r#"!{ p = "input:plugins", extra = "input:plugins#extras" }
{ search = p["search-plugin"], lint = extra.lint }"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ E = "Editing.nk", O = "Std/Object.nk",
   typed : O.StoreRef = "input:plugins#search-plugin",
   bin = "input:plugins#extras^bin", dev : O.StoreRef = "input:plugins#search-plugin^dev" }
main = pure { search = E.search, typed, lint = E.lint, cmd = bin.lint, dev }"#,
    )
    .unwrap();
    using("type='flake'\nurl='path:./missing'");
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 4);
    let outputs = &graph["outputs"];
    assert_eq!(outputs["search"], outputs["typed"]);
    for (name, output) in [
        ("search", "out"),
        ("lint", "out"),
        ("cmd", "bin"),
        ("dev", "dev"),
    ] {
        assert_eq!(outputs[name]["Selected"]["name"], output);
    }
    using("type='manifest'\npath='objects'");
    fs::write(
        dir.join("objects"),
        concat!(
            "# naktam.lock v2\n",
            "tools.editor-plugins.search-plugin=drv:/nix/store/search.drv\n",
            "tools.editor-plugins.extras.lint=drv:/nix/store/lint.drv\n"
        ),
    )
    .unwrap();
    assert_eq!(offline::read(dir, &["graph"]), graph);
    assert!(!dir.join("naktam.lock").exists());
}

#[test]
fn derived_inputs_compose_paths_and_inherit_output_without_changing_siblings() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let using = |root: &str| {
        fs::write(
            dir.join("naktam.toml"),
            format!(
                r#"[package]
name = "Demo"
source = "."
[inputs.commands]
from = "plugins"
prefix = "extras.commands"
output = "bin"
[inputs.search]
from = "plugins"
prefix = "search"
[inputs.plugins]
from = "tools"
prefix = "editor-plugins"
[inputs.tools]
{root}
prefix = "suite"
output = "out"
[inputs.unused]
from = "absent"
[inputs.absent]
type = "manifest"
path = "not-read.lock"
"#
            ),
        )
        .unwrap();
    };
    fs::write(
        dir.join("Editing.nk"),
        r#"!{ cmd = "input:commands", search = "input:search" }
{ lint = cmd.lint, find = search["quick-find"] }"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ E = "Editing.nk", tools = "input:tools",
   O = "Std/Object.nk", headers : O.StoreRef = "input:commands#lint^dev" }
main = pure { shell = tools.shell, find = E.find, lint = E.lint, headers }"#,
    )
    .unwrap();
    using("type='flake'\nurl='path:./not-needed'");
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 4);
    for (field, expected) in [
        ("shell", "out"),
        ("find", "out"),
        ("lint", "bin"),
        ("headers", "dev"),
    ] {
        assert_eq!(graph["outputs"][field]["Selected"]["name"], expected);
    }
    using("type='manifest'\npath='objects'");
    fs::write(
        dir.join("objects"),
        concat!(
            "# naktam.lock v2\n",
            "suite.shell=drv:/nix/store/shell.drv\n",
            "suite.editor-plugins.search.quick-find=drv:/nix/store/find.drv\n",
            "suite.editor-plugins.extras.commands.lint=drv:/nix/store/lint.drv\n"
        ),
    )
    .unwrap();
    assert_eq!(offline::read(dir, &["graph"]), graph);
    assert!(!dir.join("naktam.lock").exists());
}

#[test]
fn invalid_providers_and_selections_fail_before_acquisition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("objects"),
        "# naktam.lock v3\ntext=store:/nix/store/t\npart=drv:/nix/store/d.drv^out^dev\n",
    )
    .unwrap();
    let catalog = "type='manifest'\npath='objects'";
    let flake = "type='flake'\nurl='path:../tools'";
    for (config, key, message) in [
        (flake, "other#cc", "unknown input `other`"),
        (flake, "tools", "#MEMBER"),
        (flake, "tools#a^dev^out", "invalid output selector"),
        ("from='missing'", "tools#a", "unknown input `missing`"),
        ("from='tools'", "tools#a", "cyclic input reference"),
        (
            "from='other'\n[inputs.other]\nfrom='tools'",
            "tools#a",
            "cyclic input reference",
        ),
        (
            "from='other'\ntype='flake'\nurl='foo'",
            "tools#a",
            "unknown field",
        ),
        (
            "from='other'\nprefix='bad..prefix'\n[inputs.other]\ntype='flake'\nurl='foo'",
            "tools#a",
            "invalid input prefix",
        ),
        (
            "from='other'\noutput='drvPath'\n[inputs.other]\ntype='manifest'\npath='objects'",
            "tools#a",
            "invalid default output",
        ),
        (
            "from='tree'\n[inputs.tree]\ntype='git'\nurl='https://example.org/tree'\nrev='0123456789012345678901234567890123456789'",
            "tools#a",
            "single store object",
        ),
        (
            "type='git'\nurl='https://example.org/tree'\nrev='main'",
            "tools",
            "Git commit ID",
        ),
        (
            "type='git'\nurl='https://example.org/tree'\nrev='0123456789012345678901234567890123456789'",
            "tools#a",
            "single store object",
        ),
        ("type='flake'\nurl='--help'", "tools#a", "flake reference"),
        (
            "type='flake'\nurl='foo'\nprefix='x..y'",
            "tools#a",
            "invalid input prefix",
        ),
        (
            "type='manifest'\npath='objects'\nprefix='../x'",
            "tools#a",
            "invalid input prefix",
        ),
        (
            "type='flake'\nurl='foo'\nprefix='tools'",
            "tools#.a",
            "absolute member",
        ),
        (
            "type='flake'\nurl='foo'\noutput='drvPath'",
            "tools#a",
            "invalid default output",
        ),
        (
            "type='manifest'\npath='objects'\noutput=''",
            "tools#a",
            "invalid default output",
        ),
        (
            "type='git'\nurl='https://example.org/tree'\nrev='0123456789012345678901234567890123456789'\nprefix='x'",
            "tools",
            "unknown field",
        ),
        (
            "type='manifest'\npath='objects'\noutput='out'",
            "tools#text",
            "output selection does not match",
        ),
        (
            "type='manifest'\npath='objects'\noutput='out'",
            "tools#part",
            "output selection does not match",
        ),
        (
            "type='flake'\nurl='foo'\npath='other'",
            "tools#a",
            "unknown field",
        ),
        (catalog, "tools#text^out", "output selection does not match"),
        (catalog, "tools#part^bin", "output selection does not match"),
        (catalog, "tools#unknown", "no member `unknown`"),
    ] {
        fs::write(
            dir.join("naktam.toml"),
            format!("[package]\nname='App'\nsource='.'\n[inputs.tools]\n{config}\n"),
        )
        .unwrap();
        fs::write(
            dir.join("main.nk"),
            format!(
                r#"!{{ O = "Std/Object.nk", x : O.StoreRef = "input:{key}" }} main = pure {{ x }}"#
            ),
        )
        .unwrap();
        reject(offline::run(dir, &["lock"]), message);
    }
    assert!(!dir.join("naktam.lock").exists());
}

#[test]
fn static_namespace_members_preserve_kinds_outputs_and_sharing() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        r#"[package]
name = "App"
source = "."
[inputs.tools]
type = "flake"
url = "path:./no-checkout-needed"
[inputs.data]
type = "manifest"
path = "objects.lock"
[inputs.unused]
type = "manifest"
path = "missing.lock"
[inputs.theme]
type = "git"
url = "https://example.org/themes.git"
rev = "0123456789012345678901234567890123456789"
"#,
    )
    .unwrap();
    fs::write(dir.join("objects.lock"),"# naktam.lock v3\nfile=store:/nix/store/missing\nplugin=drv:/nix/store/generated.drv^out^lib\nignore=drv:/nix/store/not-imported.drv\n").unwrap();
    let source = r#"!{ O = "Std/Object.nk", p = "input:tools", bin = "input:tools^bin",
    pkgs = "input:tools^out", plugs = "input:tools#plugins^out",
    data = "input:data", unused = "input:unused", theme = "input:theme",
    same : O.StoreRef = "input:tools#cc^out" }
main = pure { cc = p.cc, selected = pkgs.cc, same, check = bin.shellcheck,
              a = pkgs.plugins["some-name"], b = plugs["some-name"],
              c = plugs["some-name"], file = data.file, plugin = data.plugin, theme }"#;
    fs::write(dir.join("main.nk"), source).unwrap();
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 7);
    let outputs = &graph["outputs"];
    assert_eq!(outputs["cc"]["Input"], "p.cc");
    assert_eq!(outputs["same"], outputs["selected"]);
    assert_eq!(outputs["selected"]["Selected"]["name"], "out");
    assert_eq!(outputs["check"]["Selected"]["name"], "bin");
    assert_eq!(outputs["a"], outputs["b"]);
    assert_eq!(outputs["b"], outputs["c"]);
    assert_eq!(
        outputs["a"]["Selected"]["drv"]["Input"],
        "pkgs.plugins.some-name"
    );
    assert_eq!(outputs["plugin"]["Selected"]["name"], "lib");
    assert_eq!(outputs["file"]["Store"], "data.file");
    assert_eq!(outputs["theme"]["Store"], "theme");
    assert_eq!(
        offline::read(
            dir,
            &["why", ".", "check", "input:bin.shellcheck", "--json"]
        )["status"],
        "direct"
    );
    reject(offline::run(dir, &["freeze"]), "unresolved external input");
    assert!(!dir.join("naktam.lock").exists());
}

#[test]
fn transitive_namespaces_share_slots_without_capturing_locals_or_breaking_recursion() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        "[package]\nname='App'\nsource='.'\n[inputs.tools]\ntype='flake'\nurl='path:./absent'\n",
    )
    .unwrap();
    fs::write(
        dir.join("Unrelated.nk"),
        r#"!{ p = "input:unknown" } { bad = p.bad }"#,
    )
    .unwrap();
    fs::write(
        dir.join("Leaf.nk"),
        r#"!{ O = "Std/Object.nk", p = "input:tools#plugins^out" }
loop : List Nat -> O.StoreRef
loop = \{ ListNil => p["foo-bar"]; ListCons x xs => loop xs; }
{ loop, extra = p.extra }"#,
    )
    .unwrap();
    fs::write(
        dir.join("Editing.nk"),
        r#"!{ L = "Leaf.nk", O = "Std/Object.nk" }
profile : O.StoreRef
profile = L.loop [1, 2]
{ profile, other = L.extra }"#,
    )
    .unwrap();
    fs::write(
        dir.join("Interface.nk"),
        r#"!{ p = "input:tools^out", bin = "input:tools#plugins^bin" }
{ profile = p.plugins["foo-bar"], exe = bin["foo-bar"] }"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ E = "Editing.nk", I = "Interface.nk", O = "Std/Object.nk" }
profile = E.profile
identity : O.StoreRef -> O.StoreRef
identity = profile => profile
main = pure { first = profile, second = I.profile, other = identity E.other, exe = I.exe }"#,
    )
    .unwrap();
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 3);
    let outputs = &graph["outputs"];
    assert_eq!(outputs["first"], outputs["second"]);
    assert_eq!(
        outputs["first"]["Selected"]["drv"]["Input"],
        "Leaf.p.foo-bar"
    );
    assert_eq!(outputs["other"]["Selected"]["drv"]["Input"], "Leaf.p.extra");
    assert_eq!(outputs["exe"]["Selected"]["name"], "bin");
    assert!(!dir.join("naktam.lock").exists());
    let explicit = offline::read(
        dir,
        &[
            "graph",
            "main.nk",
            "Interface.p.plugins.foo-bar=drv:/nix/store/a.drv^out",
            "Leaf.p.extra=drv:/nix/store/b.drv^out",
            "Interface.bin.foo-bar=drv:/nix/store/a.drv^bin",
        ],
    );
    assert_eq!(explicit["outputs"], graph["outputs"]);
}

#[test]
fn typed_module_readers_work_alone_and_share_the_entrys_selected_output() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        "[package]\nname='App'\nsource='.'\n[inputs.tools]\ntype='flake'\nurl='tools'\n",
    )
    .unwrap();
    fs::write(
        dir.join("Typed.nk"),
        r#"!{ O = "Std/Object.nk",
   reader : O.StoreRef = "input:tools#cc^dev", cc : O.ProducerRef = "input:tools#cc" }
profile = reader
{ profile, cc }"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ T = "Typed.nk", tools = "input:tools^dev" }
main = pure { a = T.profile, b = T.cc, c = tools.cc }"#,
    )
    .unwrap();
    success(offline::run(dir, &["check", "Typed.nk"]));
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 2);
    assert_eq!(graph["outputs"]["a"], graph["outputs"]["c"]);
    assert_eq!(
        graph["outputs"]["a"]["Selected"]["drv"]["Input"],
        "tools.cc"
    );
    assert_eq!(graph["outputs"]["b"]["Input"], "Typed.cc");
    for (key, message) in [
        ("input:missing#cc", "unknown input `missing`"),
        (
            "nix:other#cc",
            "imported modules must request named providers",
        ),
    ] {
        fs::write(
            dir.join("Typed.nk"),
            format!(
                r#"!{{ O = "Std/Object.nk", cc : O.ProducerRef = "{key}" }}
{{ cc, profile = cc }}"#
            ),
        )
        .unwrap();
        reject(offline::run(dir, &["check"]), message);
    }
}

#[test]
fn namespace_expansion_respects_lexical_scope_and_rejects_dynamic_keys() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        "[package]\nname='App'\nsource='.'\n[inputs.p]\ntype='flake'\nurl='tools'\n",
    )
    .unwrap();
    let file = dir.join("main.nk");
    fs::write(
        &file,
        r#"!{ p = "input:p^out" }
main = {
  take : { value : Nat } -> Nat = p => p.value;
  second : { p : { value : Nat } } -> Nat = \{ { p } => p.value; };
  p = { value = 7 };
  take p + second { p } + p.value
}"#,
    )
    .unwrap();
    assert_eq!(offline::read(dir, &["eval"]), 21);
    fs::write(
        &file,
        r#"!{ p = "input:p^out" }
main = { p = { value = p.git }; pure { default = p.value } }"#,
    )
    .unwrap();
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 1);
    assert_eq!(
        graph["outputs"]["default"]["Selected"]["drv"]["Input"],
        "p.git"
    );
    for (program, message) in [
        (
            r#"!{ p = "input:p" } main = { k = "git"; p[k] }"#,
            "static member",
        ),
        (
            r#"!{ p = "input:p" } main = p["bad#name"]"#,
            "static member",
        ),
        (r#"!{ p = "input:p^out" } main = p"#, "select a member"),
        (
            r#"!{ p = "input:p", p = "Std/Object.nk" } main = 1"#,
            "duplicate import alias",
        ),
        (
            r#"!{ p = "input:p^drvPath" } main = p.git"#,
            "invalid namespace output",
        ),
        (r#"!{ p = "input:unknown" } main = 1"#, "unknown input"),
    ] {
        fs::write(&file, program).unwrap();
        reject(offline::run(dir, &["lock"]), message);
    }
}

#[test]
fn optional_manifest_member_pins_absence_without_an_artifact() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("naktam.toml"),
        r#"[package]
name = "Demo"
source = "."
[inputs.base]
type = "manifest"
path = "objects"
[inputs.tools]
from = "base"
prefix = "kit"
output = "bin"
"#,
    )
    .unwrap();
    let objects = dir.join("objects");
    let lock = dir.join("naktam.lock");
    let main = dir.join("main.nk");
    let absent = "# naktam.lock v2\nother=store:/nix/store/not-used\n";
    fs::write(&objects, absent).unwrap();
    fs::write(
        dir.join("Local.nk"),
        r#"!{ exe : Maybe (Ref Text) = "input:tools#cc" }
{ exe }"#,
    )
    .unwrap();
    fs::write(
        &main,
        r#"!{ L = "Local.nk" }
main = (\{ Nothing => store (pure "fallback"); Just file => pure file; }) L.exe"#,
    )
    .unwrap();
    let graph = offline::read(dir, &["graph"]);
    assert_eq!(graph["inputs"], serde_json::json!({}));
    assert_eq!(offline::read(dir, &["graph", "--inputs", "objects"]), graph);
    reject(offline::run(dir, &["freeze"]), "unresolved external input");
    success(offline::run(dir, &["lock"]));
    let pinned = fs::read_to_string(&lock).unwrap();
    assert!(pinned.contains("input:tools#cc") && !pinned.contains("/nix/store/"));
    fs::remove_file(&objects).unwrap();
    success(offline::run(dir, &["sync", "--locked", "--offline"]));
    success(offline::run(dir, &["freeze"]));
    assert_eq!(offline::read(dir, &["graph", "--frozen"]), graph);
    assert_eq!(
        offline::read(dir, &["inputs", "tools", "--json"]),
        serde_json::json!([])
    );
    fs::write(
        &objects,
        "# naktam.lock v2\nkit.cc=drv:/nix/store/tool.drv\n",
    )
    .unwrap();
    reject(offline::run(dir, &["lock"]), "--update");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pinned);
    assert_eq!(offline::read(dir, &["graph"]), graph);
    let manifest = dir.join("naktam.toml");
    let original = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, original.replace("kit", "other")).unwrap();
    reject(
        offline::run(dir, &["check"]),
        "provider for `input:tools#cc` changed",
    );
    reject(offline::run(dir, &["lock"]), "--update");
    fs::write(manifest, original).unwrap();
    fs::write(
        &main,
        r#"!{ L = "Local.nk", tools = "input:tools" }
main = pure tools.cc"#,
    )
    .unwrap();
    reject(offline::run(dir, &["graph"]), "input:tools#cc");
    fs::remove_file(&lock).unwrap();
    let present = offline::read(dir, &["graph"]);
    assert_eq!(present["inputs"]["tools.cc"]["Selected"]["name"], "bin");
    fs::write(&objects, absent).unwrap();
    reject(offline::run(dir, &["graph"]), "has no member");
    fs::write(&main, r#"!{ L = "Local.nk" } main = pure {}"#).unwrap();
    fs::write(
        &objects,
        "# naktam.lock v2\nkit.cc=drv:/nix/store/tool.drv^dev\n",
    )
    .unwrap();
    reject(
        offline::run(dir, &["graph"]),
        "output selection does not match",
    );
    fs::remove_file(&objects).unwrap();
    reject(offline::run(dir, &["graph"]), "cannot read");
    fs::write(&objects, absent).unwrap();
    fs::write(
        dir.join("Local.nk"),
        r#"!{ exe : Maybe (Ref Nat) = "input:tools#cc" }
{ exe }"#,
    )
    .unwrap();
    reject(offline::run(dir, &["check"]), "Reader Std.Object.Store Nat");
}
