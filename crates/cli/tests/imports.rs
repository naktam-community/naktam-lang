use std::{fs, path::Path, process::Command};

fn run(dir: &Path, args: &[&str], error: Option<&str>) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.success(), error.is_none(), "{args:?}: {stderr}");
    if let Some(message) = error {
        assert!(
            stderr.contains(message),
            "{args:?}: expected {message}: {stderr}"
        );
    }
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn external_dependencies_keep_one_identity_and_are_replayed_in_full() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for folder in ["vendor/Algebra", "Client", "Std", "Lib/Algebra"] {
        fs::create_dir_all(dir.join(folder)).unwrap();
    }
    let basic = dir.join("vendor/Algebra/Basic.nk");
    fs::write(
        &basic,
        r#"!{ N = "Std/Nat.nk" }
Token ::= { Mark : Token; }
read : Token -> Nat
read = \{ Mark => N.succ 40; }
{ Token, Mark, read }"#,
    )
    .unwrap();
    fs::write(
        dir.join("vendor/Algebra/Group.nk"),
        "!{ B = \"Basic.nk\" }\n{ token = B.Mark }",
    )
    .unwrap();
    fs::write(
        dir.join("Client/Use.nk"),
        "!{ G = \"Lib/Algebra/Group.nk\" }\n{ token = G.token }",
    )
    .unwrap();
    // No fallback to a lookalike directory; a sibling with the same stem
    // remains a sibling, and embedded sources take priority over disk.
    fs::write(dir.join("Lib/Algebra/Basic.nk"), "not a module!").unwrap();
    fs::write(dir.join("Std/Nat.nk"), "not a module!").unwrap();
    fs::write(dir.join("Lib.nk"), "n = 1\n{ n }").unwrap();
    fs::write(
        dir.join("main.nk"),
        r#"!{ U = "Client/Use.nk", S = "Lib.nk",
    B = "Lib/Algebra/Basic.nk", V = "vendor/Algebra/Basic.nk" }
same : B.Token
same = U.token
main = V.read same + S.n"#,
    )
    .unwrap();
    let binding = "Lib=vendor";
    run(
        dir,
        &["check", "main.nk"],
        Some("missing module `Lib.Algebra.Group`"),
    );
    run(dir, &["check", "main.nk", "--library", binding], None);
    let reduced = ["check", "--library", binding, "--reduced", "main.nk"];
    run(dir, &reduced, None);
    assert_eq!(run(dir, &["eval", "--library", binding], None), "42\n");
    let bad = fs::read_to_string(&basic).unwrap().replace(
        "{ Token, Mark, read }",
        "unused : 0 === 1\nunused = Refl\n{ Token, Mark, read }",
    );
    fs::write(&basic, bad).unwrap();
    run(
        dir,
        &reduced,
        Some("Basic.nk:6:10: cannot establish evidence"),
    );
    fs::write(&basic, "!{ G = \"Lib/Algebra/Group.nk\" }\nx = 1").unwrap();
    run(dir, &reduced, Some("cyclic or excessively deep import"));
    fs::remove_file(basic).unwrap();
    run(dir, &reduced, Some("missing module `Basic`"));
}

#[test]
fn library_roots_are_explicit_and_unambiguous() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("child")).unwrap();
    fs::write(dir.join("main.nk"), "main = 0").unwrap();
    for (arg, message) in [
        ("Name", "expected --library NAME=DIR"),
        ("Lib=", "expected --library NAME=DIR"),
        ("Std=.", "reserved library name"),
        ("A.B=.", "invalid or reserved"),
        ("A=main.nk", "must be a directory"),
        ("A=missing", "cannot resolve library"),
    ] {
        run(dir, &["check", "--library", arg], Some(message));
    }
    for (arg, message) in [
        ("A=child", "duplicate library"),
        ("B=child/..", "overlapping"),
        ("B=child", "overlapping"),
    ] {
        run(
            dir,
            &["check", "--library", "A=.", "--library", arg],
            Some(message),
        );
    }
}
