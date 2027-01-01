mod abi;
use anyhow::Result;
fn eval(s: &str) -> Result<String> {
    let p = naktam_db::compile(s.into(), vec![])?;
    let v = naktam_verify::verify(p)?;
    naktam_eval::evaluate(&v)
}
#[test]
fn declaration_words_can_be_used_as_names() {
    let src = r#"!{ import = "Std/Nat.nk" }
module = 1
export = import.succ module
rec = (x : Nat) => (y : Nat) => x + y
main = { as = rec export module; x = { rec = as, import = module }; x.rec + x.import }"#;
    assert_eq!(eval(src).unwrap(), "4");
    assert_eq!(eval("main = (rec => rec 4) ((x : Nat) => x)").unwrap(), "4");
}

#[test]
fn matching_lambda_checks_both_branches_but_builds_only_one() {
    let src = r#"!{ B = "Std/Build.nk" }
make = (name : Text) => B.allocate evidence { name = name, system = "x86_64-linux", builder = "/bin/sh", args = [] }
main = pure { default = \{ True => make "yes"; False => make "no"; } (2 == 2) }"#;
    for (condition, name) in [("2 == 2", "yes"), ("2 == 3", "no")] {
        let p = naktam_db::compile(src.replace("2 == 2", condition), vec![]).unwrap();
        let graph = naktam_eval::graph(&naktam_verify::verify(p).unwrap()).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].name, name);
    }
    assert!(eval(r"main = \{ True => 1; False => True; } True").is_err());
}

#[test]
fn positive() {
    for (src, want) in [
        (include_str!("../../../tests/indexed.nk"), "2"),
        (include_str!("../../../tests/schemas.nk"), "\"test\""),
        (include_str!("../../../tests/maybe.nk"), "4"),
        (
            r"main = \{ Nothing => 0; Just x => { doubled = x * 2; doubled + 1 }; } (Just 8)",
            "17",
        ),
        ("main = { x = 2; x = x * 3; x; }", "6"),
        ("main = { x = 2; y = x + 5; y }", "7"),
        ("main = { x = 3; { x = 1, y = x }.y }", "3"),
        (
            "main = 99999999999999999999999999 + 1",
            "100000000000000000000000000",
        ),
        ("main = (divide 10 2) == 5", "True"),
        ("main = 5 === 5", "<erased>"),
        ("main = foldNat 0 (i => a => a + i) 5", "10"),
        ("main = foldList (x => a => x + a) 0 [1,2,3]", "6"),
        ("main = (overlay { x = 1 } { x = 2 }).x", "2"),
        ("main = (merge { x = 1 } { y = 2 }).y", "2"),
    ] {
        assert_eq!(
            eval(src).unwrap_or_else(|e| panic!("{src}: {e:#}")),
            want,
            "{src}"
        )
    }
}
#[test]
fn negative() {
    for src in [
        "main = divide 10 0",
        "main = 10 / 0",
        "main = ?",
        "main = { x = 1, y = x }",
        "main = { x = x; x }",
        "main = 1 + True",
        "main : 0 === 1\nmain = Refl",
        "main : Bool -> Nat\nmain = \\{ True => 1; }",
        "main : Nat -> Nat\nmain = n => main n",
        "main : Nat",
        "main = insert \"a\" 2 { a = 1 }",
        "main = merge { x = 1 } { x = 2 }",
        "main = { x = 1 }.y",
        "Bad : Type\nBad ::= { Roll : (Bad -> Nat) -> Bad; }\nmain = 1",
    ] {
        let p = naktam_db::compile(src.into(), vec![]);
        if let Ok(p) = p {
            assert!(naktam_verify::verify(p).is_err(), "{src}")
        }
    }
}
#[test]
fn greeting_requires_its_imports_and_ignores_unrelated_pins() {
    let source = include_str!("../../../examples/main.nk");
    let err = naktam_db::compile(source.into(), vec!["bash".into()]).unwrap_err();
    assert!(
        err.to_string().contains("missing artifact input `hello`"),
        "{err}"
    );
    let compat = include_str!("../../../examples/compat/main.nk");
    for (src, inputs) in [(source, &["hello"][..]), (compat, &["bash", "hello"])] {
        let keys = ["hello", "unused", "bash"].map(String::from).to_vec();
        let program = naktam_verify::verify(naktam_db::compile(src.into(), keys).unwrap()).unwrap();
        assert_eq!(program.input_keys(), inputs);
        assert_eq!(program.entry_type().unwrap().named().0, "Build");
    }
}
#[test]
fn helper_requires_evidence_even_for_an_unused_key() {
    let source = r#"use : @{keys : List Text} -> ?{Requires ["gcc"] keys} -> Packages keys -> Nat
use = pkgs => 5
main = use p"#;
    assert!(abi::verify_map(source, vec![]).is_err());
    let v = abi::verify_map(source, vec!["gcc".into()]).unwrap();
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "5");
}
#[test]
fn dynamic_package_lookup() {
    let s = r#"main = \{ Nothing => 0; Just d => 1; } p["bash"]"#;
    for (keys, want) in [(vec![], "0"), (vec!["bash".into()], "1")] {
        let v = abi::verify_map(s, keys).unwrap();
        assert_eq!(naktam_eval::evaluate(&v).unwrap(), want)
    }
}
#[test]
fn induction() {
    let s = "proof : (n : Nat) -> n === n\nproof = n => inductNat (k => k === k) Refl (k => ih => Refl) n\nmain = 1";
    assert_eq!(eval(s).unwrap(), "1");
}
#[test]
fn dependent_pairs() {
    let s = "p : Sigma Nat (n => Nat)\np = Pair 3 4\nmain = fst p + snd p";
    assert_eq!(eval(s).unwrap(), "7");
    let s = "p : Sigma Nat (n => n > 0)\np = certify 7\nmain = fst p";
    assert_eq!(eval(s).unwrap(), "7");
    assert!(eval(&s.replace("certify 7", "certify 0")).is_err());
}

#[test]
fn main_never_receives_an_implicit_manifest() {
    for source in [
        "main = pkgs => pure pkgs",
        "main : Packages [] -> Build Nat\nmain = p => pure 1",
        "f : Packages [] -> Build Nat\nf = p => pure 1\nmain = f",
        r"main = \{ _ => pure 1; }",
        r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc" }
main = p => pure cc"#,
        r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc" }
f : Nat -> Build Nat
f = n => pure n
main = { alias = f; alias }"#,
        r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc" }
main : Nat -> Build Object.ProducerRef
main = n => pure cc"#,
    ] {
        let keys = if source.starts_with('!') {
            vec!["cc".into()]
        } else {
            vec![]
        };
        let p = naktam_db::compile(source.into(), keys).unwrap();
        let Err(e) = naktam_verify::verify(p) else {
            panic!("accepted {source}")
        };
        assert!(
            e.to_string().contains("main = computation"),
            "{source}: {e}"
        );
    }
    assert_eq!(eval("f = x => x + 1\nmain = f 2").unwrap(), "3");
}

#[test]
fn only_imports_select_pins_and_only_builds_construct_graphs() {
    let compile = |s: &str| naktam_db::compile(s.into(), vec!["cc".into()]);
    let err = compile(
        r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "missing" }
main = pure cc"#,
    )
    .unwrap_err();
    assert!(err.to_string().contains("missing artifact input `missing`"));
    let v = naktam_verify::verify(compile("main = pure (Exports [])").unwrap()).unwrap();
    assert!(v.input_keys().is_empty());
    assert!(naktam_eval::graph(&v).unwrap().inputs.is_empty());
    let v = naktam_verify::verify(compile("main = { answer = 42 }").unwrap()).unwrap();
    assert!(naktam_eval::evaluate(&v).unwrap().contains("42"));
    assert!(
        naktam_eval::graph(&v)
            .unwrap_err()
            .to_string()
            .contains("Build")
    );
}

#[test]
fn retired_identity_and_allocation_spellings_do_not_select_builtins() {
    for ty in ["Drv", "Store", "Nat"] {
        let src = format!(r#"!{{ tool : {ty} = "cc" }} main = pure tool"#);
        let program = naktam_db::compile(src, vec!["cc".into()]).unwrap();
        let error = naktam_verify::verify(program).unwrap_err().to_string();
        let expected = if ty == "Nat" {
            "Type mismatch".into()
        } else {
            format!("Unknown identifier `{ty}`")
        };
        assert!(error.contains(&expected), "{error}");
    }
    for name in ["drv", "package"] {
        let src = format!(
            r#"main = {name} {{ name = "ok", system = "os", builder = "cmd", args = [] }}"#
        );
        let program = naktam_db::compile(src, vec![]).unwrap();
        let error = naktam_verify::verify(program).unwrap_err().to_string();
        assert!(
            error.contains(&format!("invalid arguments to `{name}`")),
            "{error}"
        );
    }
}

#[test]
fn renamed_store_imports_require_a_checked_reference() {
    use naktam_db::lock::Object;
    let pins = [
        ("data".into(), Object::Store("symbolic".into())),
        ("other".into(), Object::Drv("unused".into())),
    ]
    .into();
    let check = |ty: &str| {
        let source = format!(
            r#"!{{ O = "Std/Object.nk", item : Local = "data" }}
Local : Type
Local = O.{ty}
main = pure item"#
        );
        naktam_verify::verify(naktam_db::compile_with_inputs(source, &pins).unwrap())
    };
    let program = check("StoreRef").unwrap();
    assert_eq!(program.input_keys().len(), 1);
    let error = check("Store").unwrap_err().to_string();
    assert!(error.contains("expected Local, found Ref"), "{error}");
}
