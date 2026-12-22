use naktam_verify::{diagnostics, verify};

#[test]
fn syntax_and_elaboration_errors_point_to_original_tokens() {
    for (src, token) in [
        ("main = 1\nmain = 2", "main"),
        ("main = { x = 1, x = 2 }", "x"),
        ("main = \"🍵 ${n + ;}\"", ";"),
        ("main = 🍵", "🍵"),
        ("main = (42", ""),
    ] {
        let error = naktam_db::compile(src.into(), vec![]).unwrap_err();
        let start = src.rfind(token).unwrap();
        assert_eq!(
            diagnostics(error)[0].span,
            Some(start..start + token.len()),
            "{src}"
        );
    }
}

#[test]
fn checker_ranges_cover_whole_expressions_and_reordered_fields() {
    let src = r#"Bad : Type
Bad ::= { Roll : (Bad -> Nat) -> Bad; }
wrong = { x = 1; x + True }
str = "🍵 ${missing}"
main = drv { args = ["test"], name = "ok", system = "ok", builder = False }"#;
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let errors = diagnostics(verify(p).unwrap_err());
    let spans: Vec<_> = errors
        .iter()
        .map(|d| &src[d.span.clone().unwrap()])
        .collect();
    assert_eq!(spans, ["Bad", "True", "missing", "False"], "{errors:?}");
    assert_eq!(
        errors[0].span.as_ref().unwrap().start,
        src.find("Bad ::=").unwrap()
    );
    assert!(errors[2].message.contains("`missing`"));
}

#[test]
fn old_schema_names_are_not_prelude_bindings_or_reserved_words() {
    for name in ["Schema", "Record", "HasField", "Missing", "extend"] {
        assert!(!naktam_verify::is_prelude_global(name));
        assert!(!naktam_verify::prelude_names().contains(&name.to_owned()));
        for src in [format!("main = {name}"), format!("{{ exposed = {name} }}")] {
            let p = naktam_db::compile(src.clone(), vec![]).unwrap();
            let errors = diagnostics(verify(p).unwrap_err());
            assert_eq!(&src[errors[0].span.clone().unwrap()], name);
            assert!(errors[0].message.contains("Unknown identifier"));
        }
        let src = format!("{name} = 42\nmain = {name}");
        let program = verify(naktam_db::compile(src, vec![]).unwrap()).unwrap();
        assert_eq!(naktam_eval::evaluate(&program).unwrap(), "42");
    }
    // A user-defined family and its eliminators must not resolve to the
    // host carriers, even in the root module.
    let src = r#"Schema ::= { Empty : Schema; }
Record : Schema -> Type
Record ::= s => { Mk : Nat -> Record s; }
read : Record Empty -> Nat
read = \{ Mk x => x; }
main = read (Mk 42)"#;
    let program = verify(naktam_db::compile(src.into(), vec![]).unwrap()).unwrap();
    assert_eq!(naktam_eval::evaluate(&program).unwrap(), "42");
}

#[test]
fn abstract_freshness_goals_use_the_library_predicate() {
    let src = r#"!{ R = "Std/Record.nk" }
f : (ks : List Text) -> (k : Text) -> R.Fresh k ks
f = ks => k => evidence"#;
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let errors = diagnostics(verify(p).unwrap_err());
    assert_eq!(
        errors[0].message,
        "cannot establish evidence: Std.Record.Fresh k ks"
    );
}

#[test]
fn infix_division_reports_the_denominator_not_the_prelude() {
    let src = "main = 10 / (1 - 3)";
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let errors = diagnostics(verify(p).unwrap_err());
    assert_eq!(errors.len(), 1);
    assert_eq!(&src[errors[0].span.clone().unwrap()], "1 - 3");
    assert!(
        errors[0]
            .message
            .contains("cannot establish evidence: 0 > 0")
    );
}

#[test]
fn dependent_and_argument_holes_are_distinct_and_never_accepted() {
    let src = "refl : (n : Nat) -> n === n\nrefl = n => ?\nmain = divide (?) 2";
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let errors = diagnostics(verify(p).unwrap_err());
    assert_eq!(errors.len(), 2, "{errors:?}");
    for ((at, _), error) in src.match_indices('?').zip(&errors) {
        assert_eq!(error.span, Some(at..at + 1));
    }
    assert_eq!(errors[0].goal.as_deref(), Some("n : Nat\n⊢ n = n"));
    assert_eq!(errors[1].goal.as_deref(), Some("⊢ Nat"));
}

#[test]
fn cli_reports_input_location_not_temp_file() {
    let src = "-- test\nmain : Nat\nmain = True\n";
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("example.nk");
    std::fs::write(&path, src).unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_naktam"))
        .arg("check")
        .arg(&path)
        .output()
        .unwrap();
    let output = String::from_utf8(run.stderr).unwrap();
    assert!(!run.status.success());
    assert!(
        output.contains(&format!("{}:3:8: Type mismatch", path.display())),
        "{output}"
    );
    assert!(output.contains("main = True\n         ^^^^"));
}
