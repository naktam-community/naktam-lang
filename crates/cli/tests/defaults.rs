mod offline;
use naktam_verify::verify_reduced;
use std::{fs, path::Path};

fn run(source: &str) -> anyhow::Result<String> {
    let program = naktam_db::compile(
        format!("!{{ D = \"Std/Defaults.nk\", R = \"Std/Record.nk\" }}\n{source}"),
        vec![],
    )?;
    naktam_eval::evaluate(&verify_reduced(program)?)
}
fn reject(source: &str, part: &str) {
    let error = run(source).unwrap_err().to_string();
    assert!(error.contains(part), "{source}\n{error}");
}

#[test]
fn independent_patches_merge_before_filling_defaults() {
    let source = r#"
base = { flags = ["-O3"], standard = 17, debug = False }
opt = { flags = ["-O2"] }
dialect = { standard = 11 }
main = D.apply base (merge opt dialect)"#;
    let expected = r#"{ debug = False, flags = ["-O2"], standard = 11 }"#;
    assert_eq!(run(source).unwrap(), expected);
    assert_eq!(
        run(&source.replace("opt dialect", "dialect opt")).unwrap(),
        expected
    );
    reject(
        &source.replace("opt dialect", "opt opt"),
        "duplicate field `flags` in `merge`",
    );
    reject(
        &source.replace("opt dialect", "base (merge dialect opt)"),
        "duplicate fields `flags`, `standard` in `merge`",
    );
    reject("main = merge {} 42", "expected a concrete `merge` record");
}

#[test]
fn checked_partial_overrides_accept_computed_and_empty_rows() {
    let source = r#"
patch : @{d : Type} -> @{i : Type} -> ?{D.Complete d i d} -> d -> i -> d
patch = base => input => D.apply base input
base = { flags = ["a"], parallel = True }
change = x => R.insert "parallel" x (R.insert "flags" ["b"] R.empty)
main = [patch base {}, patch base (change False), patch base { flags = [] }]"#;
    assert_eq!(
        run(source).unwrap(),
        r#"[{ flags = ["a"], parallel = True }, { flags = ["b"], parallel = False }, { flags = [], parallel = True }]"#
    );
    assert_eq!(run("main = D.apply {} {}").unwrap(), "{  }");
    assert_eq!(
        run(r#"
base : { f : Nat -> Nat }
base = { f = x => 5 }
main = (D.apply base { f = x => x }).f 42"#)
        .unwrap(),
        "42"
    );
}

#[test]
fn both_partial_inputs_are_checked_even_when_overwritten() {
    let schema = "main : { name : Text, count : Nat }\nmain = D.complete ";
    for (args, msg) in [
        (
            "{} {}",
            "missing required fields `count` : Nat, `name` : Text",
        ),
        ("{ count = 1 } {}", "missing required field `name`"),
        (
            r#"{ count = True } { name = "a", count = 1 }"#,
            "expected Nat, found Bool",
        ),
        (
            r#"{ test = 1 } { name = "a", count = 1 }"#,
            "unknown default field `test`",
        ),
        (r#"{ count = 1 } { nmae = "a" }"#, "did you mean `name`"),
        (
            r#"{ count = 1 } { name = "a", count = False }"#,
            "expected Nat, found Bool",
        ),
    ] {
        reject(&format!("{schema}{args}"), msg);
    }
    reject(
        "input = { name = 1 }\nmain : { name : Text }\nmain = D.complete {} input",
        "invalid input field `name`",
    );
    reject(
        "base = { count = True }\nmain : { count : Nat }\nmain = D.complete base { count = 7 }",
        "invalid default field `count`",
    );
    reject(
        "main = D.complete { count = 3 } {}",
        "needs a result schema",
    );
    reject("main = D.Fill", "Fill");
    // A private layout cannot be manufactured by lying about its labels.
    reject(
        "main : R.Row [] (R.Cell \"x\" Nat R.End)\nmain = D.complete {} {x=1}",
        "no implementation",
    );
}

#[test]
fn context_reaches_both_records_and_later_encoder_requirements() {
    let value = run(r#"
Options : Type
Options = { callback : { name : Text } -> Text, args : List Text }
cfg : Options
cfg = D.complete { callback = x => x.name } { args = [] }
main = cfg.callback { name = "ok" }"#)
    .unwrap();
    assert_eq!(value, r#""ok""#);
    let src = r#"!{ D = "Std/Defaults.nk", R = "Std/RecordGadt.nk" }
Config : Type -> Type
Config = s => { commands : List Text, settings : s }
Triggers : Type
Triggers = { commands : List Text }
base : Triggers
base = { commands = [] }
text : R.Encode Text Text
text = { encode = x => x }
bool : R.Encode Bool Text
bool = { encode = \{ True => "yes"; False => "no"; } }
setup : @{input : Type} -> @{ks : List Text} -> @{r : Type}
     -> ?{D.Complete Triggers input (Config (R.Row ks r))}
     -> ?{R.Fields Text r} -> input -> R.Entries Text
setup = input => {
  cfg : Config (R.Row ks r) = D.complete base input;
  R.fields Text cfg.settings
}
custom = { settings = { color = "blue", enabled = True } }
main = setup custom"#;
    let p = naktam_db::compile(src.into(), vec![]).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&verify_reduced(p).unwrap()).unwrap(),
        r#"[{ key = "color", value = "blue" }, { key = "enabled", value = "yes" }]"#
    );
}

#[test]
fn deep_is_explicit_and_lists_replace() {
    let base = r#"base = { editing = { size = 2, ui = { wrap = True, icon = "a" } }, flags = ["a"] }
patch = { wrap = False }
"#;
    let expected = r#"{ editing = { size = 2, ui = { icon = "a", wrap = False } }, flags = [] }"#;
    for input in ["patch", "{ wrap = False }"] {
        let src =
            format!("{base}main = D.deep base {{ editing = {{ ui = {input} }}, flags = [] }}");
        assert_eq!(run(&src).unwrap(), expected);
        reject(&src.replace("D.deep", "D.apply"), "Type mismatch");
    }
    reject(
        &format!("{base}main = D.deep base {{ editing = {{ extra = 1 }} }}"),
        "unknown input field `extra`",
    );
    reject(
        &format!("{base}x = {{ editing = {{ ui = {{ wrap = 1 }} }} }}\nmain = D.deep base x"),
        "editing.ui.wrap",
    );
}

fn wide(size: usize) -> (String, String) {
    let mut fields = vec![];
    let mut defaults = vec![];
    let mut input = vec![];
    let mut expected = vec![];
    for i in 0..size {
        fields.push(format!("f{i:04} : Nat"));
        if i % 3 != 1 {
            defaults.push(format!("f{i:04} = 0"));
        }
        if i % 3 != 0 {
            input.push(format!("f{i:04} = {i}"));
        }
        expected.push(format!("f{i:04} = {}", if i % 3 == 0 { 0 } else { i }));
    }
    input.reverse();
    let source = format!(
        "!{{ D = \"Std/Defaults.nk\" }}\nmain : {{ {} }}\nmain = D.complete {{ {} }} {{ {} }}",
        fields.join(","),
        defaults.join(","),
        input.join(",")
    );
    (source, format!("{{ {} }}", expected.join(", ")))
}

#[test]
fn wide_and_permuted_products_preserve_the_target_layout() {
    let (source, expected) = wide(65);
    let p = naktam_db::compile(source, vec![]).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&verify_reduced(p).unwrap()).unwrap(),
        expected
    );
}

#[test]
#[ignore = "release scale measurement; asserts values, not wall time"]
fn defaults_scale() {
    use std::time::Instant;
    for size in [8, 32, 128, 512, 1024] {
        let (source, expected) = wide(size);
        let mut check = vec![];
        let mut eval = vec![];
        for sample in 0..6 {
            let p = naktam_db::compile(source.clone(), vec![]).unwrap();
            let start = Instant::now();
            let program = verify_reduced(p).unwrap();
            let checked = start.elapsed();
            let start = Instant::now();
            let result = naktam_eval::evaluate(&program).unwrap();
            let evaluated = start.elapsed();
            assert_eq!(result, expected);
            if sample != 0 {
                check.push(checked);
                eval.push(evaluated);
            }
        }
        check.sort();
        eval.sort();
        println!(
            "{size:4} fields: verify {:?}, evaluate and render {:?}",
            check[2], eval[2]
        );
    }
}

#[test]
fn public_package_builder_keeps_selected_outputs_and_shared_producer() {
    let root = Path::new(offline::ROOT).join("examples/defaults");
    let graph = |dir: &Path| {
        offline::read(
            dir,
            &[
                "graph",
                "main.nk",
                "gcc=drv:/nix/store/gcc.drv^bin",
                "clang=drv:/nix/store/clang.drv^bin",
                "source=store:/nix/store/source",
            ],
        )
    };
    let g = graph(&root);
    assert_eq!(g["outputs"]["alias"], g["outputs"]["default"]);
    assert_eq!(g["nodes"].as_array().unwrap().len(), 2);
    for (name, tool, flag, system) in [
        ("default", "clang", "-O2", "x86_64-linux"),
        ("arm", "gcc", "-Os", "aarch64-linux"),
    ] {
        let n = &g["nodes"][g["outputs"][name]["Node"].as_u64().unwrap() as usize];
        assert_eq!(n["builder"][1]["Named"]["drv"]["Input"], tool);
        assert_eq!(n["builder"][1]["Named"]["name"], "bin");
        assert_eq!(n["system"], system);
        assert_eq!(n["args"][1][0]["Literal"], flag);
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::copy(root.join("Package.nk"), dir.join("Package.nk")).unwrap();
    let src = fs::read_to_string(root.join("main.nk")).unwrap();
    fs::write(
        dir.join("main.nk"),
        src.replace("source, compiler = clang", "compiler = clang, source"),
    )
    .unwrap();
    assert_eq!(g, graph(dir));
    fs::write(
        dir.join("main.nk"),
        src.replace(
            "name = \"small\", source",
            "name = \"small\", source, compiler = clang",
        ),
    )
    .unwrap();
    let selected = graph(dir);
    assert!(!selected["nodes"].to_string().contains("gcc"));
}
