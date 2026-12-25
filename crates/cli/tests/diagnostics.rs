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
    let src = r#"!{ B = "Std/Build.nk" }
Bad : Type
Bad ::= { Roll : (Bad -> Nat) -> Bad; }
wrong = { x = 1; x + True }
str = "🍵 ${missing}"
main : B.Drv
main = { args = ["test"], name = "ok", system = "ok", builder = False }"#;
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
    // Former carrier names are ordinary declarations, including their eliminators.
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

fn cli_error(src: &str, flags: &[&str]) -> String {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad.nk");
    std::fs::write(&path, src).unwrap();
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_naktam"))
        .arg("check")
        .args(flags)
        .arg(path)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(1));
    String::from_utf8(run.stderr).unwrap()
}

#[test]
fn alias_mismatch_retains_both_names_and_locates_a_late_nested_field() {
    let fields = (0..256)
        .map(|i| format!("f{i} : Nat"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "Want : Type\nWant = {{ {fields}, z : {{ item : Bool }} }}\n\
                       Got : Type\nGot = {{ {fields}, z : {{ item : Nat }} }}\n\
                       bad : Got -> Want\nbad = x => x\n"
    );
    let brief = cli_error(&src, &[]);
    assert!(brief.contains("expected Want, found Got"), "{brief}");
    assert!(brief.contains("First difference at .z.item: expected Bool, found Nat"));
    assert!(!brief.contains("f123 : Nat"));
    let verbose = cli_error(&src, &["--verbose", "--reduced"]);
    assert!(verbose.contains("After reduction: expected { f0 : Nat"));
    assert!(verbose.contains("f123 : Nat"));
    let src = "bad : { a : Nat } -> { a : Nat, b : Bool }\nbad = x => x";
    assert!(cli_error(src, &[]).contains(".b: missing field"));
    assert!(
        cli_error(&src.replace("a : Nat, b : Bool", "b : Bool"), &[]).contains("missing field")
    );
}

#[test]
fn record_values_in_type_indices_report_the_conflicting_field() {
    let fields = (0..32).map(|i| format!("f{i} = {i}, ")).collect::<String>();
    let types = (0..32).map(|i| format!("f{i} : Nat, ")).collect::<String>();
    let src = format!(
        r#"Inputs = {{ {types}z : {{ headers : Text, shared : Text }} }}
Image : Inputs -> Type
Image ::= deps => {{ Configured : Image deps; }}
selected : Image {{ {fields}z = {{ headers = "dev", shared = "out" }} }}
selected = Configured
bad : Image {{ {fields}z = {{ headers = "dev", shared = "bin" }} }}
bad = selected"#
    );
    let brief = cli_error(&src, &[]);
    assert!(
        brief.contains(r#"z = { headers = "dev", shared = "bin" }"#),
        "{brief}"
    );
    assert!(!brief.contains("#product."), "{brief}");
    assert!(
        brief.contains(r#"First difference at .argument 1.z.shared: expected "bin", found "out""#),
        "{brief}"
    );
}

#[test]
fn indexed_reader_compares_output_names_under_a_common_binder() {
    let src = r#"!{ Object = "Std/Object.nk" }
Read : { select : Object.ProducerRef -> Object.Store } -> Type
Read ::= policy => { Accepted : Read policy; }
provided : Read { select = d => output d "out" }
provided = Accepted
wanted : Read { select = tool => output tool "bin" }
wanted = provided"#;
    let brief = cli_error(src, &[]);
    assert!(
        brief.contains(r#".select.body.argument 2: expected "bin", found "out""#),
        "{brief}"
    );
}

#[test]
fn each_error_is_bounded_including_long_utf8_source_and_caret() {
    let atom = "🍵".repeat(5000);
    let text = format!("main : Nat\nmain = {{ ignored = \"{atom}\"; True }}");
    let brief = cli_error(&text, &[]);
    assert!(
        brief.len() <= 8192 && brief.contains("True }") && brief.contains("^^^^"),
        "{brief}"
    );
    let verbose = cli_error(&text, &["--reduced", "--verbose"]);
    assert!(verbose.contains(&atom));
    let src = format!("bad : Nat\nbad = \"{atom}\"\nother : Bool\nother = 1");
    let errors = cli_error(&src, &[]);
    assert!(errors.len() <= 8192);
    assert!(errors.contains("expected Nat, found Text"));
    assert!(errors.contains("expected Bool, found Nat"));
}

#[test]
fn implicit_and_dictionary_failures_explain_the_constraint() {
    let src = "sample : @{p : Nat -> Prop} -> (n : Nat) -> p n -> Nat\n\
               sample = n => h => n\nbad : (x : Nat) -> x === x -> Nat\nbad = x => h => sample x h";
    let msg = cli_error(src, &[]);
    assert!(
        msg.contains("Cannot infer hidden argument `p : Nat -> Prop`"),
        "{msg}"
    );
    let src = "unused : @{p : Prop} -> Nat\nunused = 1\nmain = unused";
    assert!(cli_error(src, &[]).contains("hidden argument `p : Prop`"));
    let src = "Equal : Type -> Type\nEqual = a => { equal : a -> a -> Bool }\n\
               bools : Equal Bool\nbools = { equal = a => b => True }\n\
               main : Equal Nat\nmain = evidence";
    let msg = cli_error(src, &[]);
    assert!(msg.contains("no implementation of Equal Nat"));
    assert!(msg.contains("bools provides Equal Bool: argument 1 does not match"));
}

#[test]
fn bounded_reduction_diagnostic_is_not_a_second_chance_to_accept() {
    let mut src = "A0 : Type\nA0 = Nat\n".to_string();
    for i in 1..=128 {
        src += &format!("A{i} : Type\nA{i} = A{}\n", i - 1);
    }
    src += "test : A128 -> Nat\ntest = x => x";
    for flags in [&[][..], &["--verbose"]] {
        let msg = cli_error(&src, flags);
        assert!(msg.contains("Reduction limit:"), "{msg}");
        assert!(msg.contains("A128"));
    }
}

#[test]
fn embedded_match_lowering_points_at_the_matching_lambda() {
    let src = r"Box ::= { Pack : Type -> Box; }
decode : Box -> Type
decode = b => (\{ Pack a => a; }) b";
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    let error = diagnostics(verify(p).unwrap_err()).remove(0);
    assert!(error.message.contains("cannot lower matching lambda"));
    let highlight = &src[error.span.unwrap()];
    assert!(
        highlight.contains("Pack a => a") && !highlight.contains("b =>"),
        "{highlight}"
    );
}

#[test]
fn identical_printed_types_identify_shadowed_binders() {
    let src = "bad : (x : Nat) -> x === x -> (x : Nat) -> x === x\nbad = x => h => x => h";
    let msg = cli_error(src, &[]);
    assert!(msg.contains("distinct binders with the same name"), "{msg}");
}

#[test]
fn printed_hole_retains_the_goal_when_context_is_truncated() {
    let fields = (0..600)
        .map(|i| format!("f{i} : Nat"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!("bad : {{ {fields} }} -> Nat\nbad = r => ?");
    let program = naktam_db::compile(src, vec![]).unwrap();
    let analysis = naktam_verify::analyze(&program);
    let errors = diagnostics(verify(program).unwrap_err());
    assert_eq!(analysis.errors, errors);
    let goal = errors[0].goal.as_deref().unwrap();
    assert!(goal.len() <= 8192 && goal.ends_with("⊢ Nat"));
    assert!(errors[0].message.contains("truncated"));
}
