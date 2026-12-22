use naktam_verify::{Verified, analyze, verify};

fn check(src: &str) -> anyhow::Result<Verified> {
    verify(naktam_db::compile(src.into(), vec![])?)
}
fn eval(src: &str) -> String {
    naktam_eval::evaluate(&check(src).unwrap()).unwrap()
}
fn reject(src: &str, message: &str) {
    let err = check(src).expect_err(src).to_string();
    assert!(err.contains(message), "{src}\n{err}");
}

#[test]
fn typed_and_inferred_bindings_share_sequential_scope() {
    let src = r#"!{ V = "Std/Vec.nk" }
main = {
  xs : List Nat = [];
  n = 1;
  v : V.Vec Nat n = V.singleton 3;
  n : Nat = n + V.head v;
  p : n === 4 = Refl;
  r : { value : Nat, rest : List Nat } = { value = n, rest = xs };
  listCons r.value r.rest
}"#;
    assert_eq!(eval(src), "[4]");
    reject(
        &src.replace("n === 4", "n === 3"),
        "cannot establish evidence",
    );
    reject("main = { x : Nat = True; 0 }", "expected Nat");
    reject("main = { x : 1 = 1; 0 }", "expected a type");
    reject("main = { x : Nat = x; x }", "Unknown identifier `x`");
    reject("main = { x : T = 1; T = Nat; x }", "Unknown identifier `T`");
}

#[test]
fn local_types_check_functions_pairs_and_patterns() {
    let src = r#"main = {
  id : {a : Type} -> a -> a = x => x;
  get : Maybe Nat -> Nat = \{ Nothing => 0; Just x => x; };
  pos : Sigma Nat (n => n > 0) = certify 4;
  { flag = id True, num = id (get (Just (fst pos))) }
}"#;
    assert_eq!(eval(src), "{ flag = True, num = 4 }");
    reject(
        &src.replace("certify 4", "certify 0"),
        "cannot establish evidence",
    );
}

#[test]
fn local_hover_definition_and_hole_goal() {
    let src = "main = { xs : List Nat = []; xs }";
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    let start = src.find("xs").unwrap();
    let use_at = src.rfind("xs").unwrap();
    let info = report
        .info
        .iter()
        .find(|i| i.span == (use_at..use_at + 2))
        .unwrap();
    assert_eq!(info.ty, "List Nat");
    assert_eq!(info.definition, Some(start..start + 2));
    let src = "main = { x : Nat = ?; x }";
    let at = src.find('?').unwrap();
    let report = analyze(&naktam_db::compile(src.into(), vec![]).unwrap());
    assert_eq!(report.errors[0].span, Some(at..at + 1));
    assert!(report.errors[0].goal.as_ref().unwrap().contains("⊢ Nat"));
}

#[test]
fn inferred_locals_share_constraints_but_never_guess() {
    assert_eq!(eval("main = { xs = []; listCons 1 xs }"), "[1]");
    assert_eq!(eval("main = { xs = []; ys : List Nat = xs; ys }"), "[]");
    assert_eq!(eval("main = [ { xs = []; xs }, [1] ]"), "[[], [1]]");
    reject(
        "main = { xs = []; y = listCons 1 xs; listCons True xs }",
        "Type mismatch",
    );
    reject("main = { xs = []; 1 }", "ambiguous");
    reject("main = { xs = []; xs }", "ambiguous");
    reject("main = Nothing", "ambiguous");
    reject("main = []", "ambiguous");
    reject("f = x => []\nmain = 1", "ambiguous");
    reject(
        "f = { xs = []; (a : Type) => (x : a) => listCons x xs }\nmain = 1",
        "Type mismatch",
    );
}

#[test]
fn data_guides_callbacks_and_partial_applications() {
    let src = r#"!{ L = "Std/List.nk" }
main = {
  names = L.map (x => x.name) [{ name = "Naktam" }];
  getNames : List ({ name : Text }) -> List Text = L.map (x => x.name);
  values = L.map (\{ Just x => x; Nothing => 0; }) [Just 1, Nothing];
  plusOne : List Nat -> List Nat = L.map (x => x + 1);
  { names = names, more = getNames [{ name = "ok" }], values = plusOne values }
}"#;
    assert_eq!(
        eval(src),
        r#"{ more = ["ok"], names = ["Naktam"], values = [2, 1] }"#
    );
    reject(&src.replace("x.name", "x.missing"), "missing field");
    assert_eq!(
        eval("main = foldNat (x => x) (i => f => x => f x + 1) 2 5"),
        "7"
    );
}

#[test]
fn result_guides_constructor_checking_but_cannot_supply_false_evidence() {
    let src = r#"!{ List = "Std/List.nk" }
main : List (Sigma Nat (n => n > 0))
main = List.map (x => certify 3) [1, 2]"#;
    assert_eq!(eval(src), "[Pair 3 <erased>, Pair 3 <erased>]");
    reject(
        &src.replace("certify 3", "certify 0"),
        "cannot establish evidence",
    );
}

#[test]
fn simple_top_level_parameters_generalize_independently() {
    let src = r#"identity = x => x
first = x => y => x
main = { number = identity 42, text = identity "hello", flag = first (identity True) 0 }"#;
    let verified = check(src).unwrap();
    assert_eq!(verified.types["identity"], "{a : Type} -> (x : a) -> a");
    assert_eq!(
        verified.types["first"],
        "{a : Type} -> {b : Type} -> (x : a) -> (y : b) -> a"
    );
    assert_eq!(
        naktam_eval::evaluate(&verified).unwrap(),
        r#"{ flag = True, number = 42, text = "hello" }"#
    );
    reject("identity = x => x\nmain = identity Type", "Type mismatch");
    reject("main = { id = x => x; a = id 1; id True }", "Type mismatch");
}

#[test]
fn partial_override_supplies_field_types_without_changing_the_schema() {
    let src = r#"main = {
  base = { names = ["a"], count = 3, first = Just 0 };
  override base { names = [], first = Nothing }
}"#;
    assert_eq!(eval(src), "{ count = 3, first = Nothing, names = [] }");
    let callback = r#"main = {
  base = { name = "test", f = (x : Nat) => x };
  updated = override base { f = x => x + 1 };
  updated.f 9
}"#;
    assert_eq!(eval(callback), "10");
    reject(&src.replace("names = []", "names = [1]"), "expected Text");
    reject(&src.replace("names = []", "other = 1"), "preserve field");
}
