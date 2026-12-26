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
fn implicit_result_keeps_the_goal_before_arithmetic_simplification() {
    let src = r"Void : Prop
Void = (p : Prop) -> p
absurd : @{p : Prop} -> Void -> p
absurd = h => h p
Goal : Nat -> Prop
Goal = n => 0 === 0 + n
law : (n : Nat) -> Void -> Goal n
law = n => h => absurd h";
    check(&src.replace("absurd h", "absurd @{Goal n} h")).unwrap();
    check(src).unwrap();
    reject(
        &src.replace("absurd h", "Refl"),
        "cannot establish evidence",
    );
    reject(
        &src.replace("-> Goal n", "-> Nat"),
        "expected Prop, found Type",
    );
}

#[test]
fn equality_inference_preserves_evidence_inside_projected_endpoints() {
    let src = r#"!{ Object = "Std/Object.nk" }
same : (d : Object.ProducerRef) -> d === d
same = d => Refl
headers : Packages ["cc", "other"] -> Object.Store
headers = p => transport (d => Object.Store) (PROOF) (output p.cc "dev")"#;
    let with = |proof| src.replace("PROOF", proof);
    for proof in [
        "same p.other",
        "sym (same p.other)",
        "trans (same p.other) (same p.other)",
    ] {
        check(&with(proof)).unwrap();
    }
    reject(&with("same p.missing"), r#"Member "missing""#);
    reject(&with("trans (same p.other) (same p.cc)"), "Type mismatch");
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
  id : @{a : Type} -> a -> a = x => x;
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
fn transparent_type_aliases_expose_callback_domains() {
    let src = r#"Computes : (Nat -> Nat) -> Prop
Computes = f => (x : Nat) -> f x === x
apply : (f : Nat -> Nat) -> Computes f -> (x : Nat) -> f x === x
apply = f => calc => x => calc x
main = apply (x => x) (x => Refl) 0"#;
    check(src).unwrap();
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
    assert_eq!(verified.types["identity"], "@{a : Type} -> (x : a) -> a");
    assert_eq!(
        verified.types["first"],
        "@{a : Type} -> @{b : Type} -> (x : a) -> (y : b) -> a"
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

#[test]
fn hidden_lambdas_and_applications_consume_one_parameter_in_order() {
    let src = r#"first : @{a : Type} -> @{b : Type} -> a -> b -> a
first = @{t} => @{_} => (x : t) => y => x
specialized = first @{Nat}
identity = @{a : Type} => (x : a) => x
main = {
  local = @{t : Type} => (x : t) => x;
  [first 1 True, first @{Nat} 2 False, first @{Nat} @{Bool} 3 True,
   specialized 4 True, specialized @{Text} 5 "ok", identity @{Nat} 6,
   local 7, local @{Nat} 8, (@{t : Type} => (x : t) => x) @{Nat} 9]
}"#;
    assert_eq!(eval(src), "[1, 2, 3, 4, 5, 6, 7, 8, 9]");
    assert!(check(src).unwrap().types["specialized"].starts_with("@{b : Type}"));
    reject(
        &src.replace("first @{Nat} 2", "first @{Bool} 2"),
        "Type mismatch",
    );
    reject("f = @{a} => 1", "hidden lambda needs");
    reject("f = ?{bad : Nat} => bad", "named record interface");
    reject("f : Nat -> Nat\nf = @{n} => n", "ordinary parameter");
    reject(
        "f : Nat -> Nat\nf = n => n\nmain = f @{1}",
        "no implicit parameter",
    );
}

#[test]
fn dictionary_and_proof_lambdas_preserve_their_resolution_mode() {
    let src = r#"Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
nat : Equal Nat
nat = { equal = x => y => x == y }
same = @{a : Type} => ?{d : Equal a} => d.equal
via : @{a : Type} -> ?{Equal a} -> a -> a -> Bool
via = @{_} => ?{impl} => same
atNat = same @{Nat}
prove = (n : Nat) => ?{p : n === n} => n
main = [same 1 1, via @{Nat} ?{{ equal = x => y => False }} 2 2,
        atNat ?{nat} 3 3, same @{Nat} (prove 1 ?{Refl}) (prove 1)]"#;
    assert_eq!(eval(src), "[True, False, True, True]");
    assert!(check(src).unwrap().types["same"].contains("?{d : Equal a}"));
    for (from, to, err) in [
        ("via @{Nat}", "via", "expected @{...}"),
        ("@{_} => ?{impl}", "?{impl}", "expected @{...}"),
        ("?{impl} =>", "@{impl} =>", "expected ?{...}"),
        ("atNat ?{nat}", "atNat @{nat}", "expected ?{...}"),
        ("prove 1 ?{Refl}", "prove 1 @{Refl}", "expected ?{...}"),
    ] {
        reject(&src.replace(from, to), err);
    }
}

const EXISTS: &str = r"Exists : @{a : Type} -> (a -> Prop) -> Prop
Exists = p => (r : Prop) -> ((x : a) -> p x -> r) -> r
exists : @{a : Type} -> @{p : a -> Prop} -> (x : a) -> p x -> Exists p
exists = x => h => r => k => k x h
elim : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
    -> Exists p -> ((x : a) -> p x -> q) -> q
elim = e => k => e q k
";

#[test]
fn dependent_products_determine_hidden_predicates_in_both_directions() {
    let src = r"Alias : (Nat -> Prop) -> Prop
Alias = p => Exists p
intro : Exists @{Nat} (n => n === 3)
intro = exists 3 Refl
captured : (m : Nat) -> m === m -> Alias (n => n === m)
captured = m => h => exists m h
forward : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
       -> Exists p -> ((x : a) -> p x -> q) -> q
forward = e => k => elim e k
viaLocal : (p : Nat -> Prop) -> (m : Nat) -> p m -> Exists p
viaLocal = p => m => h => { e : Exists p = exists m h; e }
constant : (q : Prop) -> q -> Exists @{Nat} (x => q)
constant = q => h => exists 0 h";
    check(&format!("{EXISTS}{src}")).unwrap();
    reject(
        &format!("{EXISTS}{}", src.replace("exists 3 Refl", "exists 4 Refl")),
        "cannot establish evidence",
    );
}

#[test]
fn predicate_inference_survives_projection_and_local_refactorings() {
    let src = r"PairNat : Type
PairNat = Sigma Nat (x => Nat)
Point : Type
Point = { coords : Sigma PairNat (v => Nat) }
read : Point -> Nat
read = pt => snd (fst pt.coords)
project : (pt : Point) -> Exists @{Nat} (x => x === read pt)
project = pt => exists (snd (fst pt.coords)) Refl
bound : (pt : Point) -> Exists @{Nat} (x => x === snd (fst pt.coords))
bound = pt => { n = read pt; exists n Refl }";
    check(&format!("{EXISTS}{src}")).unwrap();
}

#[test]
fn direct_family_arguments_take_precedence_without_function_eta() {
    let src = r"Pred : Type -> Type
Pred = a => a -> Prop
Box : (Nat -> Prop) -> Type
Box ::= p => { Pack : ((x : Nat) -> p x) -> Box p; }
use : @{p : Pred Nat} -> ((x : Nat) -> p x) -> Box p -> Nat
use = f => b => 0
id : @{a : Type} -> a -> a
id = x => x
both : (q : Nat -> Prop) -> ((x : Nat) -> q x) -> Box q -> Nat
both = q => f => b => use f (id b)
only : @{p : Pred Nat} -> ((x : Nat) -> p x) -> Nat
only = f => 1
viaAlias : ((x : Nat) -> x === x) -> Nat
viaAlias = f => only f";
    check(src).unwrap();
    check(&src.replace("Box q -> Nat", "Box (x => q x) -> Nat")).unwrap();
    reject(
        "eta : (q : Nat -> Prop) -> (f : (Nat -> Prop) -> Prop) -> f q -> f (x => q x)\neta = q => f => h => h",
        "Type mismatch",
    );
}

#[test]
fn predicate_inference_never_guesses_from_samples_or_captures_other_binders() {
    let sample = r"sample : @{p : Nat -> Prop} -> (n : Nat) -> p n -> Nat
sample = n => h => n
bad : (x : Nat) -> x === x -> Nat
bad = x => h => sample x h";
    reject(sample, "Type mismatch");
    check(&sample.replace("sample x h", "sample @{n => n === n} x h")).unwrap();
    for (pattern, actual) in [
        ("p 3", "x === x"),
        ("p (NatSucc x)", "x === x"),
        ("p x", "x === y"),
        ("p y", "x === y"),
    ] {
        let src = format!(
            "use : @{{p : Nat -> Prop}} -> ((x : Nat) -> (y : Nat) -> {pattern}) -> Nat\n\
             use = f => 1\n\
             bad : ((x : Nat) -> (y : Nat) -> {actual}) -> Nat\n\
             bad = f => use f"
        );
        reject(&src, "Type mismatch");
    }
    reject(
        r"use : @{p : Nat -> Prop} -> ((x : Nat) -> p x) -> ((x : Nat) -> p x) -> Nat
use = f => g => 1
bad : ((x : Nat) -> x === 0) -> ((x : Nat) -> x === 1) -> Nat
bad = f => g => use f g",
        "Type mismatch",
    );
}

#[test]
fn pair_construction_exposes_aliases_without_guessing_a_family() {
    let src = r#"Both : Type -> Type
Both = a => Sigma a (x => a)
Alias : Type -> Type
Alias = a => Both a
Same : Type -> Type
Same = a => Sigma a (x => x === x)
make : (a : Type) -> a -> a -> Alias a
make = a => x => y => Pair x y
main = {
  p : Both Bool = Pair True False;
  q : Same Nat = certify 3;
  { flag = snd p, value = snd (make Nat 0 (fst q)) }
}"#;
    assert_eq!(eval(src), "{ flag = False, value = 3 }");
    reject(
        &src.replace("Pair True False", "Pair True 0"),
        "expected Bool",
    );
    reject(&src.replace("certify 3", "Pair 3 False"), "Type mismatch");
    reject(
        &src.replace("Pair True False", "certify True"),
        "proposition-valued family",
    );
    reject("main = Pair 1 2", "pair needs an expected Sigma type");
    reject(
        "F : Type -> Type\nF = a => List a\nx : F Nat\nx = Pair 1 2",
        "expected a dependent pair",
    );
    reject(
        "F : Type -> Type\nF = a => Sigma Nat (n => n === 0)\nx : F Bool\nx = Pair 1 Refl",
        "cannot establish evidence",
    );
}

#[test]
fn record_proof_fields_recognize_predicates_bound_by_the_field_itself() {
    let src = r#"Void : Prop
Void = (p : Prop) -> p
R : Type
R = { empty : Void -> Void, at : (p : Nat -> Prop) -> p 0 -> p 0, data : Nat -> Nat }
r : R
r = { empty = h => h, at = p => h => h, data = n => n }
main = r.data 4"#;
    assert_eq!(eval(src), "4");
    reject(&src.replace("p => h => h", "p => h => 0"), "Type mismatch");
    reject(
        &src.replace("empty = h => h", "empty = h => True"),
        "Type mismatch",
    );
}

#[test]
fn nested_function_applications_in_record_laws_keep_distinct_binders() {
    let src = r#"wrap : (Bool -> Bool) -> Bool -> Bool
wrap = f => x => f x
R : (Bool -> Bool) -> Type
R = f => { law : wrap (wrap (wrap f)) === wrap f, other : Bool }
make : (f : Bool -> Bool) -> R f
make = f => { law = Refl, other = False }
get : (f : Bool -> Bool) -> R f -> Bool
get = f => r => r.other
main = get (x => x) (make (x => x))"#;
    assert_eq!(eval(src), "False");
    reject(
        &src.replace("=== wrap f", "=== f"),
        "cannot establish evidence",
    );
    reject(&src.replace("r.other", "r.law"), "Type mismatch");
}

#[test]
fn nested_product_binders_survive_projection_and_override() {
    let src = r#"Delay : Type -> Type
Delay = a => Nat -> a
R : Type
R = { callback : Delay (Delay Bool), other : Bool }
get : R -> Bool
get = r => r.other
change : R -> R
change = r => override r { other = False }
main = get (change { callback = x => y => True, other = True })"#;
    assert_eq!(eval(src), "False");
    reject(&src.replace("other = False", "other = 0"), "Type mismatch");
}
