//! Exercise both verification paths, checking rejection diagnostics as well as status.
#[allow(dead_code)]
mod offline;
use offline::{ROOT, run};
use serde_json::Value;
use std::{fs, path::Path};

fn check(dir: &Path, name: &str, errors: &[&str]) {
    for reduced in [false, true] {
        let mut args = vec!["check"];
        if reduced {
            args.push("--reduced")
        }
        args.push(name);
        let out = run(dir, &args);
        let err = String::from_utf8(out.stderr).unwrap();
        assert_eq!(
            out.status.code(),
            Some(i32::from(!errors.is_empty())),
            "{args:?}: {err}"
        );
        for error in errors {
            assert!(err.contains(error), "{args:?}: expected {error} in {err}")
        }
        if name == "R13-wide.nk" {
            assert!(
                err.len() <= 8192 && err.contains("1024 fields") && err.contains("bad = r => r")
            );
            args.insert(1, "--verbose");
            let verbose = run(dir, &args);
            assert_eq!(verbose.status.code(), Some(1));
            let err = String::from_utf8(verbose.stderr).unwrap();
            assert!(err.contains("f1023 : Nat") && err.contains("f999 : Nat"));
        }
    }
}

#[test]
fn embedded_foundations() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("Std")).unwrap();
    fs::write(dir.join("Std/Integer.nk"), "this must never be loaded\n").unwrap();
    for module in [
        "Setoid",
        "Respectful",
        "SetoidMap",
        "NatLaws",
        "Integer",
        "IntegerScale",
        "Rational",
        "RationalLaws",
    ] {
        let file = format!("{module}.nk");
        fs::write(dir.join(&file), format!("!{{ M = \"Std/{module}.nk\" }}\n")).unwrap();
        check(dir, &file, &[]);
    }
    let fixtures = Path::new(ROOT).join("tests/foundations");
    let negative: Value =
        serde_json::from_slice(&fs::read(fixtures.join("negative.json")).unwrap()).unwrap();
    let mut names = vec![];
    for entry in fs::read_dir(fixtures).unwrap() {
        let file = entry.unwrap();
        let name = file.file_name().into_string().unwrap();
        if name.ends_with(".nk") {
            fs::copy(file.path(), dir.join(&name)).unwrap();
            names.push(name)
        }
    }
    names.sort();
    assert!(!names.is_empty());
    for name in names {
        let errors: Vec<&str> = negative[&name]
            .as_array()
            .into_iter()
            .flatten()
            .map(|v| v.as_str().unwrap())
            .collect();
        check(dir, &name, &errors)
    }
    fs::copy(
        Path::new(ROOT).join("tests/math-foundations.nk"),
        dir.join("Arithmetic.nk"),
    )
    .unwrap();
    check(dir, "Arithmetic.nk", &[]);
    let result = run(dir, &["eval", "Arithmetic.nk"]);
    assert!(result.status.success());
    assert_eq!(
        result.stdout,
        b"[True, False, True, False, True, True, False]\n"
    );
}

#[test]
fn replay_probes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let dec = r#"Void : Prop
Void = (p : Prop) -> p
Dec : Prop -> Type
Dec ::= p => { Yes : p -> Dec p; No : (p -> Void) -> Dec p; }
stable : (p : Prop) -> Dec p -> ((p -> Void) -> Void) -> p
"#;
    let ops = r#"Ops : Type -> Type
Ops = a => { inv : a -> a }
inverse : @{a : Type} -> Ops a -> a -> a
inverse = g => x => g.inv x
"#;
    let exists = r#"Exists : @{a : Type} -> (a -> Prop) -> Prop
Exists = p => (r : Prop) -> ((x : a) -> p x -> r) -> r
exists : @{a : Type} -> @{p : a -> Prop} -> (x : a) -> p x -> Exists p
exists = x => h => r => k => k x h
existsElim : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
          -> Exists p -> ((x : a) -> p x -> q) -> q
existsElim = e => k => e q k
{ Exists, exists, existsElim }
"#;
    let intro = r#"!{ L = "Logic.nk" }
example : L.Exists @{Nat} (n => n === 3)
example = L.exists "#;
    let elim = r#"!{ L = "Logic.nk" }
example : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
       -> L.Exists p -> ((x : a) -> p x -> q) -> q
example = e => k => L.existsElim "#;
    fs::write(dir.join("Ops.nk"), format!("{ops}{{ Ops, inverse }}\n")).unwrap();
    fs::write(dir.join("Logic.nk"), exists).unwrap();
    for (name, prefix, body, error) in [
        (
            "R01.nk",
            dec,
            r#"stable = p => \{ Yes h => nn => h; No nh => nn => nn nh p; }"#,
            "",
        ),
        (
            "R02.nk",
            dec,
            r#"stable = p => d => nn => (\{ Yes h => h; No nh => nn nh p; }) d"#,
            "",
        ),
        (
            "R03.nk",
            dec,
            r#"stable = p => d => nn => {
  f : Dec p -> p = \{ Yes h => h; No nh => nn nh p; };
  f d
}"#,
            "",
        ),
        (
            "R04.nk",
            "",
            r#"Both : Type -> Type
Both = a => Sigma a (x => a)
unwrap : @{a : Type} -> Both a -> Sigma a (x => a)
unwrap = pair => pair"#,
            "",
        ),
        (
            "R05.nk",
            ops,
            r#"law : @{a : Type} -> (g : Ops a) -> (x : a) -> inverse g x === g.inv x
law = g => x => Refl"#,
            "",
        ),
        (
            "R06.nk",
            "",
            r#"!{ G = "Ops.nk" }
law : @{a : Type} -> (g : G.Ops a) -> (x : a) -> G.inverse g x === g.inv x
law = g => x => Refl"#,
            "",
        ),
        (
            "R07.nk",
            "",
            r#"empty : @{a : Type} -> List a
empty = []
values : List Nat
values = empty"#,
            "",
        ),
        (
            "R07-intro-explicit.nk",
            intro,
            r#"@{Nat} @{n => n === 3} 3 Refl"#,
            "",
        ),
        ("R07-intro-inferred.nk", intro, r#"3 Refl"#, ""),
        ("R07-elim-explicit.nk", elim, r#"@{a} @{p} @{q} e k"#, ""),
        ("R07-elim-inferred.nk", elim, r#"e k"#, ""),
        (
            "R08.nk",
            "",
            r#"eta : (a : Type) -> (u : a -> Prop) -> (o : (a -> Prop) -> Prop)
    -> o u -> o (x => u x)
eta = a => u => o => h => h"#,
            "Type mismatch",
        ),
        (
            "R09.nk",
            "",
            r#"Group : Type -> Type
Group = a => { one : a, law : one === one }"#,
            "Unknown identifier `one`",
        ),
        (
            "R10.nk",
            "",
            r#"Cat : Type
Cat = { obj : Type }"#,
            "record fields must have small types",
        ),
        (
            "R11.nk",
            "",
            r#"irrelevant : (p : Prop) -> (x : p) -> (y : p) -> x === y
irrelevant = p => x => y => Refl"#,
            "cannot establish evidence",
        ),
        (
            "R12.nk",
            ops,
            r#"first : Ops Nat
first = { inv = x => x }
second : Ops Nat
second = { inv = x => 0 }
choose : ?{o : Ops Nat} -> Nat
choose = o.inv 1
main = choose"#,
            "ambiguous implementation",
        ),
    ] {
        fs::write(dir.join(name), format!("{prefix}{body}\n")).unwrap();
        let errors = [error];
        check(dir, name, if error.is_empty() { &[] } else { &errors });
    }
    for (name, width) in [("R13.nk", 256), ("R13-wide.nk", 1024)] {
        let fields = (0..width)
            .map(|i| format!("f{i} : Nat"))
            .collect::<Vec<_>>()
            .join(", ");
        fs::write(
            dir.join(name),
            format!("bad : (r : {{ {fields} }}) -> Nat\nbad = r => r\n"),
        )
        .unwrap();
        check(dir, name, &["Type mismatch"]);
    }
}
