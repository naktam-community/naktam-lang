use std::process::{Command, Output};

// Verification, graph lowering and Nix emission must work without Nix on PATH.
fn run(cmd: &str, source: &str, args: &[&str]) -> Output {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("main.nk"), source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir.path())
        .env("PATH", "")
        .args([cmd, "main.nk"])
        .args(args)
        .output()
        .unwrap()
}

fn reject(cmd: &str, source: &str, args: &[&str], message: &str) {
    let result = run(cmd, source, args);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && result.stdout.is_empty());
    assert!(error.contains(message), "{cmd}: {error}");
}

#[test]
fn both_backends_fail_before_touching_the_store_or_emitting_code() {
    for cmd in ["emit", "add", "build"] {
        reject(
            cmd,
            "main : Nat\nmain = True",
            &[],
            "main.nk:2:8: Type mismatch",
        );
        reject(
            cmd,
            "discard : {a : Type} -> a -> Nat\ndiscard = x => 0\np : 0 === 0\np = Refl\nmain = discard p",
            &[],
            "main.nk:5:1: core check failed:",
        );
        reject(
            cmd,
            "main = { default = 1 }",
            &[],
            "default is not a derivation",
        );
        reject(
            cmd,
            r#"main = { default = drv { name = "bad.drv", system = "x", builder = "x", args = [] } }"#,
            &[],
            "invalid derivation name",
        );
    }
}

#[test]
fn passthrough_needs_no_nodes_and_keeps_the_checked_input_set() {
    let source = "main = pkgs => { default = pkgs.tool }";
    let result = run("emit", source, &["unused", "tool"]);
    assert!(result.status.success(), "{:?}", result.stderr);
    let nix = String::from_utf8(result.stdout).unwrap();
    assert!(nix.contains(r#"builtins.attrNames inputs == [ "tool" "unused" ]"#));
    assert!(nix.contains(r#""default" = inputs."tool".out;"#));
    assert!(!nix.contains("builtins.derivation"));
    assert_eq!(
        nix.as_bytes(),
        run("emit", source, &["tool", "unused"]).stdout
    );
    reject(
        "build",
        source,
        &["tool", "--output", "other"],
        "unknown output `other`",
    );
    reject(
        "build",
        source,
        &["tool=nixpkgs#hello"],
        "expected tool=/nix/store/",
    );
    reject("emit", source, &["tool=path"], "emit takes input names");
}

#[test]
fn project_defaults_and_overrides_work_without_store_access() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("project");
    std::fs::create_dir(&project).unwrap();
    let lock = project.join("naktam.lock");
    let pins = include_str!("../../../examples/naktam.lock");
    std::fs::write(&lock, pins).unwrap();
    std::fs::write(dir.path().join("naktam.lock"), "invalid parent lock").unwrap();
    std::fs::write(
        project.join("main.nk"),
        "main = pkgs => { default = pkgs.hello }",
    )
    .unwrap();
    let run = |cwd: &std::path::Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(cwd)
            .env("PATH", "")
            .args(args)
            .output()
            .unwrap()
    };
    let default = run(&project, &["emit"]);
    assert!(default.status.success(), "{:?}", default.stderr);
    assert_eq!(
        default.stdout,
        run(dir.path(), &["emit", "project/main.nk"]).stdout
    );
    assert!(
        !String::from_utf8(default.stdout)
            .unwrap()
            .contains("/nix/store/")
    );
    assert!(
        !run(&project, &["check", "main.nk", "bash"])
            .status
            .success()
    );
    assert!(run(&project, &["check"]).status.success());

    // Failed validation, including a missing nix executable, cannot replace pins.
    for args in [
        vec!["lock"],
        vec!["lock", "bad=../bad.drv"],
        vec!["lock", pins.lines().nth(1).unwrap()],
    ] {
        assert!(!run(&project, &args).status.success());
        assert_eq!(std::fs::read_to_string(&lock).unwrap(), pins);
    }
    for bad in [
        "# naktam.lock v2\n".to_owned(),
        format!("{pins}{}\n", pins.lines().nth(1).unwrap()),
        format!("{pins}oops=./file.drv\n"),
    ] {
        std::fs::write(&lock, bad).unwrap();
        let failed = run(&project, &["check"]);
        assert!(!failed.status.success());
        assert!(String::from_utf8_lossy(&failed.stderr).contains("naktam.lock"));
        assert!(
            run(&project, &["check", "main.nk", "hello"])
                .status
                .success()
        );
    }
}
