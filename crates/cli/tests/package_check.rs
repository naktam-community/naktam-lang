//! Offline, manifest-driven checks. No synthetic file is written to the package.
mod offline;
use offline::run;
use std::{fs, path::Path};

fn write(root: &Path, file: &str, text: &str) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn check(dir: &Path, args: &[&str], errors: &[&str]) {
    let mut command = vec!["package", "check"];
    command.extend_from_slice(args);
    let out = run(dir, &command);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.success(),
        errors.is_empty(),
        "{command:?}: {stderr}"
    );
    assert!(out.stdout.is_empty());
    for error in errors {
        assert!(stderr.contains(error), "expected {error:?} in {stderr}");
    }
}

#[test]
fn public_modules_are_imports_in_their_own_scope_not_standalone_entries() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(
        d,
        "naktam.toml",
        "[package]\nname='Example'\npublic=['Api.nk', 'Nested/Other.nk']\n",
    );
    write(d, "src/Api.nk", "value = 1\n{ value }");
    write(
        d,
        "src/Nested/Other.nk",
        "!{ P = \"Private.nk\" }\nvalue = P.n\n{ value }",
    );
    write(d, "src/Nested/Private.nk", "{ n = 2 }");
    write(d, "src/Draft.nk", "bad : Nat\nbad = True");
    check(d, &[], &[]);
    check(&d.join("src/Nested"), &["--lib"], &[]);
    write(d, "main.nk", "invalid : Bool\ninvalid = 3\nmain = invalid");
    check(d, &[], &["main.nk", "Bool", "Nat"]);
    check(d, &["--lib"], &[]);
    fs::remove_file(d.join("main.nk")).unwrap();
    assert!(!d.join("src/<public>").exists());
    assert!(!d.join("naktam.package.lock").exists());
    write(d, "src/Nested/Private.nk", "n : Nat\nn = True\n{ n }");
    check(
        d,
        &[],
        &["public modules", "Nested/Private.nk", "Nat", "Bool"],
    );
    // A method that just checked each file as a root would miss this rule.
    write(d, "src/Nested/Private.nk", "{ n = 2 }");
    write(
        d,
        "src/Api.nk",
        r#"!{ O = "Std/Object.nk", x : O.ProducerRef = "nix:fake#hello" }
{ n = 3 }"#,
    );
    assert!(run(d, &["check", "src/Api.nk"]).status.success());
    check(
        d,
        &[],
        &["Api.nk", "imported modules must request named providers"],
    );
}

#[test]
fn named_targets_use_the_package_providers_without_fetching() {
    check(Path::new(offline::ROOT), &["examples/providers"], &[]);
}

#[test]
fn local_public_paths_cannot_be_redirected_by_a_dependency_alias() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname='Base'\nsource='.'\npublic=['Base/Api.nk']\n[dependencies]\nBase={path='../dep'}\n",
    );
    write(
        d,
        "dep/naktam.toml",
        "[package]\nname='Lib'\npublic=['Api.nk']\n",
    );
    write(d, "dep/src/Api.nk", "{ n = 1 }");
    write(
        d,
        "app/Base/Api.nk",
        "!{ D = \"Base/Api.nk\" }\nx : Bool\nx = D.n\n{ x }",
    );
    check(d, &["app"], &["package resolve"]);
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    let lock = fs::read(d.join("app/naktam.package.lock")).unwrap();
    check(d, &["app"], &["app/Base/Api.nk", "Bool", "Nat"]);
    write(
        d,
        "app/Base/Api.nk",
        "!{ D = \"Base/Api.nk\" }\n{ x = D.n }",
    );
    check(d, &["app"], &[]);
    let graph = offline::read(d, &["package", "graph", "app", "--json"]);
    assert_eq!(graph["packages"]["Base"]["name"], "Lib");
    write(d, "dep/src/Api.nk", "{ n = 2 }");
    check(d, &["app"], &["package `Base` source changed"]);
    assert_eq!(fs::read(d.join("app/naktam.package.lock")).unwrap(), lock);
}

#[test]
fn public_modules_and_targets_are_separate_checks_with_symbolic_inputs() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(
        d,
        "naktam.toml",
        r#"[package]
name='Tools'
public=['Api.nk']
[targets]
default='Main.nk'
other='Other.nk'
"#,
    );
    write(
        d,
        "src/Api.nk",
        r#"!{ O = "Std/Object.nk", cc : O.StoreRef = "input:tools#cc" }
{ compiler = cc }"#,
    );
    write(d, "src/Main.nk", "main = 4");
    write(d, "src/Other.nk", "main : Nat\nmain = True");
    check(d, &["--lib"], &["unknown input `tools`"]);
    write(
        d,
        "example.lock",
        "# naktam.lock v2\nTools.Api.cc=drv:/nix/store/compiler.drv^bin\n",
    );
    let inputs = ["--inputs", "example.lock"];
    check(d, &["--lib", "--inputs", "example.lock"], &[]);
    check(d, &inputs, &["target `other`", "Other.nk"]);
    write(d, "src/Other.nk", "main = 42");
    check(d, &inputs, &[]);
    write(
        d,
        "example.lock",
        "# naktam.lock v2\nTools.Api.cc=drv:/nix/store/compiler.drv\n",
    );
    check(d, &inputs, &["public modules", "Api.nk"]);
    assert!(!d.join("src/naktam.lock").exists());
}

#[test]
fn check_never_succeeds_by_silently_skipping_requested_entries() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let package = "[package]\nname='Lib'\nsource='.'\n";
    write(d, "naktam.toml", package);
    check(d, &[], &["no public modules"]);
    write(d, "main.nk", "main = 1");
    check(d, &[], &[]);
    check(d, &["--lib"], &["no public modules"]);
    for (module, error) in [
        ("Missing.nk", "missing public module"),
        ("../Other.nk", "invalid public module"),
        ("Bad\"name.nk", "invalid public module"),
    ] {
        write(d, "naktam.toml", &format!("{package}public=['{module}']\n"));
        check(d, &[], &[error]);
    }
    for args in [["--lib", "--lib"], [".", "."], ["--json", "."]] {
        check(d, &args, &["usage:"]);
    }
    check(d, &["--inputs"], &["expected --inputs FILE"]);
}

#[test]
fn checked_pin_uses_candidate_imports_for_public_modules_and_every_target() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (old, new) = ("a".repeat(40), "b".repeat(40));
    let manifest = format!(
        r#"[package]
name='App'
public=['Api.nk']
[dependencies]
Lib={{ git='https://packages.invalid/lib', rev='{old}' }}
[targets]
default='Main.nk'
other='Other.nk'
"#
    );
    write(d, "naktam.toml", &manifest);
    for (rev, value) in [(&old, "42"), (&new, "True")] {
        let dep = d.join(".naktam/deps").join(rev);
        write(
            &dep,
            "naktam.toml",
            "[package]\nname='Lib'\npublic=['N.nk']\n",
        );
        write(&dep, "src/N.nk", &format!("{{ n = {value} }}"));
    }
    let api = |ty| format!("!{{ L = \"Lib/N.nk\" }}\nn : {ty}\nn = L.n\n{{ n }}");
    write(d, "src/Api.nk", &api("Nat"));
    write(d, "src/Main.nk", "main = 0");
    write(
        d,
        "src/Other.nk",
        "!{ L = \"Lib/N.nk\" }\nmain : Nat\nmain = L.n",
    );
    assert!(run(d, &["package", "resolve"]).status.success());
    check(d, &[], &[]);
    let lock = d.join("naktam.package.lock");
    let original = fs::read(&lock).unwrap();
    let unchanged = || {
        assert_eq!(fs::read_to_string(d.join("naktam.toml")).unwrap(), manifest);
        assert_eq!(fs::read(&lock).unwrap(), original);
        assert!(!d.join("src/<public>").exists());
        assert!(!d.join("src/naktam.sources").exists());
    };
    let preview = offline::read(
        d,
        &[
            "package",
            "pin",
            "Lib",
            "--rev",
            &new,
            "--dry-run",
            "--json",
        ],
    );
    let checked = |rev: &str, dry_run: bool, expected: &[&str]| {
        let mut args = vec!["package", "pin", "Lib", "--rev", rev, "--check", "--json"];
        if dry_run {
            args.push("--dry-run");
        }
        let out = run(&d.join("src"), &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.success(),
            expected.is_empty(),
            "{args:?}: {stderr}"
        );
        for error in expected {
            assert!(stderr.contains(error), "expected {error:?} in {stderr}");
        }
        let diff: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        if rev == new {
            assert_eq!(diff, preview);
        } else {
            assert_eq!(diff["changes"], serde_json::json!([]));
        }
    };
    checked(
        &new,
        true,
        &["pin not applied", "public modules", "Api.nk", "Nat", "Bool"],
    );
    unchanged();
    write(d, "src/Api.nk", &api("Bool"));
    // Even an empty diff must not bypass a requested check.
    checked(&old, true, &["public modules", "Api.nk"]);
    checked(
        &new,
        false,
        &[
            "pin not applied",
            "target `other`",
            "Other.nk",
            "Nat",
            "Bool",
        ],
    );
    unchanged();
    write(
        d,
        "src/Other.nk",
        "!{ L = \"Lib/N.nk\" }\nmain : Bool\nmain = L.n",
    );
    checked(&new, true, &[]);
    unchanged();
    check(d, &[], &["public modules"]);
    checked(&new, false, &[]);
    check(d, &[], &[]);
    assert_eq!(
        fs::read_to_string(d.join("naktam.toml")).unwrap(),
        manifest.replace(&old, &new)
    );
    assert_ne!(fs::read(lock).unwrap(), original);
}

#[test]
fn pin_checks_symbolic_inputs_only_when_requested() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let rev = "a".repeat(40);
    write(
        d,
        "naktam.toml",
        &format!(
            "[package]\nname='App'\nsource='.'\n[dependencies]\nLib={{git='https://packages.invalid/lib',rev='{rev}'}}\n"
        ),
    );
    write(
        &d.join(".naktam/deps").join(&rev),
        "naktam.toml",
        "[package]\nname='Lib'\nsource='.'\n",
    );
    write(
        d,
        "main.nk",
        "!{ O = \"Std/Object.nk\", cc : O.StoreRef = \"cc\" }\nmain = pure { cc }",
    );
    write(
        d,
        "ci.lock",
        "# naktam.lock v2\ncc=drv:/nix/store/compiler.drv^bin\n",
    );
    assert!(run(d, &["package", "resolve"]).status.success());
    let pin = |flags: &[&str]| {
        let mut args = vec!["package", "pin", "Lib", "--rev", &rev, "--dry-run"];
        args.extend_from_slice(flags);
        run(d, &args)
    };
    let missing = pin(&["--check"]);
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("missing artifact input `cc`"),
        "{missing:?}"
    );
    let ok = pin(&["--inputs", "ci.lock", "--check"]);
    assert!(ok.status.success(), "{ok:?}");
    assert_eq!(ok.stdout, b"no source dependency changes\n");
    for flags in [
        &["--inputs", "ci.lock"][..],
        &["--check", "--check"],
        &["--check", "--inputs"],
        &["--check", "--inputs", "ci.lock", "--inputs", "ci.lock"],
    ] {
        let out = pin(flags);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("usage:"));
    }
    assert!(!d.join("naktam.lock").exists());
}

#[test]
fn public_then_named_then_lookup_errors_have_stable_priority() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(
        d,
        "naktam.toml",
        "[package]\nname='Pkg'\npublic=['Api.nk']\n[targets]\na='A.nk'\nalias='A.nk'\nb='B.nk'\nlast='Missing.nk'\n",
    );
    write(d, "src/Api.nk", "value : Nat\nvalue = True\n{ value }");
    write(d, "src/A.nk", "main : Nat\nmain = False");
    write(d, "src/B.nk", "main = missing");
    check(d, &[], &["checking public modules", "Api.nk"]);
    write(d, "src/Api.nk", "{ value = True }");
    check(d, &[], &["checking target `a`", "A.nk"]);
    write(d, "src/A.nk", "main = True");
    check(d, &[], &["checking target `b`", "B.nk"]);
    write(d, "src/B.nk", "main = False");
    check(d, &[], &["cannot resolve target `last`"]);
}
