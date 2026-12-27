mod offline;
use offline::run;
use std::{fs, path::Path};

fn ok(dir: &Path, args: &[&str]) {
    let result = run(dir, args);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn fails(dir: &Path, args: &[&str], reason: &str) {
    let result = run(dir, args);
    let msg = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && msg.contains(reason), "{msg}");
}

#[test]
fn offline_exports_are_repeatable_and_checked_without_writing() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::write(root.join("main.nk"), r#"!{ B = "Std/Build.nk" }
main = {
  d = B.allocate evidence { name = "shared", system = "x86_64-linux", builder = "/bin/false", args = ["$HOME"], outputs = ["out", "dev"] };
  pure { default = d, headers = output d "dev" }
}"#).unwrap();
    let cmd = [
        "export",
        "flake",
        "--output",
        "pkg",
        "--main-program",
        "default=demo",
    ];
    let check = [&cmd[..], &["--check"]].concat();
    fails(root, &check, "missing or stale");
    assert!(!root.join("pkg").exists());
    ok(root, &cmd);
    ok(root, &check);
    let file = root.join("pkg/naktam.generated.nix");
    let text = fs::read_to_string(&file).unwrap();
    assert_eq!(text.matches("builtins.derivation {").count(), 1);
    assert!(text.contains(r#""headers" = drv0."dev";"#));
    assert!(text.contains(r#""\$HOME""#));
    let flake = root.join("pkg/flake.nix");
    assert!(
        fs::read_to_string(&flake)
            .unwrap()
            .contains("mainProgram = \"demo\"")
    );
    fails(
        root,
        &[&cmd[..], &["--system", "aarch64-linux"]].concat(),
        "does not cross-compile",
    );
    fs::write(&file, format!("{text}# stale\n")).unwrap();
    fails(root, &check, "missing or stale");
    fs::write(&flake, "# handwritten").unwrap();
    fails(root, &cmd, "refusing to overwrite");
    assert_eq!(
        fs::read_to_string(file).unwrap(),
        format!("{text}# stale\n")
    );
    assert_eq!(fs::read_to_string(flake).unwrap(), "# handwritten");
}

#[test]
fn offline_providers_use_one_source_without_resolving_any_installable() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("naktam.toml"),
        r#"[package]
name = "Consumer"
source = "."
[inputs.tools]
type = "flake"
url = "git+https://example.org/tools.git"
prefix = "kit"
output = "bin"
"#,
    )
    .unwrap();
    fs::write(
        root.join("main.nk"),
        r#"!{ tools = "input:tools" }
main = pure { default = tools.foo, extra = tools.bar }
"#,
    )
    .unwrap();
    ok(root, &["export", "flake", "--output", "."]);
    let flake = fs::read_to_string(root.join("flake.nix")).unwrap();
    assert_eq!(flake.matches("example.org").count(), 1);
    let expr = fs::read_to_string(root.join("naktam.generated.nix")).unwrap();
    assert!(!expr.contains("/nix/store/"));
    assert!(expr.contains(r#"legacyPackages."x86_64-linux"."kit"."foo""#));
    assert!(expr.contains(r#"."bin";"#));
}

#[test]
fn local_sources_require_explicit_wiring() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("main.nk"),
        r#"!{ O = "Std/Object.nk", tool : O.StoreRef = "nix:./local#tool^bin" }
main = pure tool
"#,
    )
    .unwrap();
    fails(root, &["export", "flake", "--output", "."], "not portable");
    ok(root, &["export", "nix", "--output", "manual.nix"]);
    let expr = fs::read_to_string(root.join("manual.nix")).unwrap();
    assert!(expr.contains(r#"inputs."tool"."bin""#));
    assert!(!expr.contains("./local"));
}

#[test]
fn manifest_inputs_keep_symbolic_keys_and_require_manual_nix_wiring() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entry = format!("{}/examples/providers", offline::ROOT);
    let graph = offline::read(root, &["graph", &entry]);
    fails(
        root,
        &["export", "flake", &entry, "--output", "."],
        "no portable flake source",
    );
    ok(root, &["export", "nix", &entry, "--output", "manual.nix"]);
    let expr = fs::read_to_string(root.join("manual.nix")).unwrap();
    assert!(!expr.contains("/nix/store/"));
    for key in graph["inputs"].as_object().unwrap().keys() {
        assert!(expr.contains(&format!("inputs.\"{key}\".\"out\"")));
    }
}

#[test]
fn native_builder_files_are_content_addressed_and_executable() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entry = format!("{}/examples/native.nk", offline::ROOT);
    let cmd = ["export", "flake", &entry, "--output", "."];
    let check = [&cmd[..], &["--check"]].concat();
    ok(root, &cmd);
    ok(root, &check);
    let builder = fs::read_dir(root)
        .unwrap()
        .map(|item| item.unwrap().path())
        .find(|p| {
            p.file_name()
                .unwrap()
                .to_str()
                .unwrap()
                .starts_with("naktam-builder-")
        })
        .unwrap();
    fs::set_permissions(&builder, fs::Permissions::from_mode(0o644)).unwrap();
    fails(root, &check, "missing or stale");
    ok(root, &cmd);
    ok(root, &check);
    fs::write(&builder, "other content").unwrap();
    fails(root, &check, "missing or stale");
    fails(root, &cmd, "refusing to overwrite");
}

#[test]
fn deferred_exports_do_not_turn_into_import_from_derivation() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entry = format!("{}/examples/documents/dynamic.nk", offline::ROOT);
    fs::write(root.join("inputs"), "# naktam.lock v2\na=store:/nix/store/a\nb=store:/nix/store/b\nc=store:/nix/store/c\ncollection=store:/nix/store/collection\n").unwrap();
    fails(
        root,
        &[
            "export",
            "nix",
            &entry,
            "--inputs",
            "inputs",
            "--output",
            "manual.nix",
        ],
        "static construction",
    );
    assert!(!root.join("manual.nix").exists());
}
