use anyhow::Result;
use naktam_verify::{Verified, verify};

fn checked(s: &str) -> Result<Verified> {
    verify(naktam_db::compile(s.into(), vec![])?)
}
fn eval(s: &str) -> String {
    naktam_eval::evaluate(&checked(s).unwrap()).unwrap()
}

#[test]
fn prelude_definitions_compute_in_conversion_and_at_runtime() {
    let src = r#"
same : (x : Nat) -> (n : Nat) -> ?{n > 0} -> divide x n === (x / n)
same = x => n => Refl
quotient = divide 21
get : Option Nat -> Nat
get = foldOption 0 (x => x)
p : get (Some (quotient 3)) === foldBool 8 7 False
p = Refl
q : (b : Bool) -> b === b
q = inductBool (b => b === b) Refl Refl
main = [get None, get (Some (quotient 3)), recBool (b => Nat) 8 7 True]
"#;
    let v = checked(src).unwrap();
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[0, 7, 8]");
    assert!(v.definitions()["divide"].references_global("#nat.quotient"));
    assert!(v.definitions()["divide"].references_global("#order.nonzero"));
    assert!(!v.definitions().contains_key("sym"));
    assert!(!v.types.contains_key("divide"));
    assert!(checked("quotient = divide 21\nmain = quotient 0").is_err());
    assert!(checked("Option a ::= None | Some Nat").is_err());
    assert!(checked("Bool ::= True | False | Other").is_err());
}

#[test]
fn compact_integers_agree_with_unoptimized_naktam_arithmetic() {
    // The named copy receives no shortcuts in normalization or evaluation.
    let defs = include_str!("../../verify/src/naturals.nk");
    let src = format!(
        r"{defs}
ordinary : Nat -> Nat -> List Nat
ordinary = x => y => [add x y, multiply x y, subtract x y]
compact : Nat -> Nat -> List Nat
compact = x => y => [x + y, x * y, x - y]
cases : (Nat -> Nat -> List Nat) -> List (List Nat)
cases = f => [f 0 0, f 0 3, f 3 0, f 2 3, f 4 2]
agreement : cases ordinary === cases compact
agreement = Refl
cancel : (x : Nat) -> (y : Nat) -> NatSucc x - NatSucc y === x - y
cancel = x => y => Refl
one : (x : Nat) -> x * 1 === x
one = x => Refl
big = 1000000000000000000000000000000
square : big * big === 1000000000000000000000000000000000000000000000000000000000000
square = Refl
main = {{ same = cases ordinary == cases compact, large = (big + 1) * big - big * big }}"
    );
    let v = checked(&src).unwrap();
    for op in ["+", "*", "-", "add", "multiply", "subtract"] {
        assert!(!v.definitions()[op].references_global(op));
        assert!(v.definitions()[op].references_global("recNat"));
    }
    assert!(!v.definitions().contains_key("subtractSelf"));
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ large = 1000000000000000000000000000000, same = True }"
    );
}

#[test]
fn division_matches_an_ordinary_copy_of_the_checked_countdown() {
    let worker = include_str!("../../verify/src/arithmetic.nk");
    let src = format!(
        r"{worker}
positive : Nat -> Prop
positive = \{{ NatZero => (r : Prop) -> r; NatSucc n => 0 === 0; }}
nz : (k : Nat) -> (NatSucc k === 0) -> (r : Prop) -> r
nz = k => eq => rewrite positive eq Refl
ordinary : Nat -> Nat -> Nat
ordinary = x => k => quotient x (NatSucc k) (nz k) k
fast : Nat -> Nat -> Nat
fast = x => k => x / NatSucc k
cases : (Nat -> Nat -> Nat) -> List Nat
cases = f => [f 0 0, f 5 0, f 2 2, f 3 2, f 4 2, f 8 2, f 11 3]
agree : cases ordinary === cases fast
agree = Refl
big = 1000000000000000000000000000000
large : (big * big + 1) / big === big
large = Refl
main = {{ same = cases ordinary == cases fast, large = (big * big + 1) / big }}"
    );
    let v = checked(&src).unwrap();
    for name in ["#nat.quotient", "quotient"] {
        assert!(!v.definitions()[name].references_global(name));
        assert!(v.definitions()[name].references_global("recNat"));
        assert!(!v.host_layouts().contains_key(name));
    }
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ large = 1000000000000000000000000000000, same = True }"
    );
}

#[test]
fn checked_laws_can_expose_dependent_functions_and_propositions() {
    let src = r"Result : Nat -> Type
Result = \{ NatZero => Nat -> Nat; NatSucc n => Nat; }
f : (n : Nat) -> Result (n - n)
f = n => x => x
g : (n : Nat) -> Nat
g = n => f n 4
P : Nat -> Prop
P = \{ NatZero => 0 === 0; NatSucc n => 0 === 1; }
proof : (x : Nat) -> P (x - x)
proof = x => Refl
main = g 3";
    assert_eq!(naktam_eval::evaluate(&checked(src).unwrap()).unwrap(), "4");
}

#[test]
fn arithmetic_operators_use_global_telescopes_without_reserving_local_names() {
    let src = r#"nonzero = n => n
quotient = n => n + 3
f : (divide : Nat -> Nat -> Nat) -> Nat
f = divide => (21 / 3) + divide 2 5
main = f (x => y => quotient (nonzero (x * y)))"#;
    assert_eq!(eval(src), "20");
    assert!(checked(&src.replace("21 / 3", "21 / 0")).is_err());
    assert!(!naktam_verify::prelude_names().iter().any(|n| matches!(
        n.as_str(),
        "+" | "-" | "*" | "/" | ">" | "<" | ">=" | "<=" | "quotient" | "nonzero"
    )));
}

#[test]
fn packages_are_known_maps_with_checked_keys_and_values() {
    let src = r#"
replace : Packages ["cc"] -> KnownMap Drv ["cc"]
replace = p => override p { cc = p.cc }
main : KnownMap Drv ["cc"] -> Nat
main = p => foldOption 0 (d => 1) ((replace p)["cc"])
"#;
    let run = |s: &str| verify(naktam_db::compile(s.into(), vec!["cc".into()])?);
    assert_eq!(naktam_eval::evaluate(&run(src).unwrap()).unwrap(), "1");
    assert!(checked(src).is_err());
    assert!(run(&src.replace("cc =", "missing =")).is_err());
    assert!(run(&src.replace("p.cc", "1")).is_err());
    assert!(
        run(r#"main : KnownMap Nat ["cc"] -> Nat
main = p => p.cc"#)
        .is_err()
    );
}

#[test]
fn map_interfaces_preserve_typed_indices_without_running_them() {
    let src = r#"keys : Nat -> List Text
keys = \{ NatZero => ["a"]; NatSucc n => ["b"]; }
Tools : Nat -> Type
Tools = n => Packages (keys (n / 2))
read : (n : Nat) -> Tools n -> Option Drv
read = n => p => p["x"]
update : (n : Nat) -> ?{Member "a" (keys (n / 2))} -> Tools n -> Tools n
update = n => p => override p { a = p.a }
manifest : Drv -> List Text
manifest = d => ["a"]
main : Packages (manifest (drv { name = "index", system = "os", builder = "x", args = [] })) -> { default : Drv }
main = p => { default = (override p { a = (update 0 p).a }).a }"#;
    let v = verify(naktam_db::compile(src.into(), vec!["a".into()]).unwrap()).unwrap();
    let graph = naktam_eval::graph(&v).unwrap();
    assert!(graph.nodes.is_empty());
    assert!(v.definitions()["main"].references_global("manifest"));
    assert_eq!(
        graph.outputs["default"],
        naktam_eval::Ref::Input("a".into())
    );
    assert_eq!(
        v.host_layouts()["#map.probe"],
        [false, false, true, true, true, true, true]
    );
    for adapter in ["#map.get", "#map.lookup"] {
        assert!(!v.host_layouts().contains_key(adapter));
    }
    assert!(v.definitions()["#map.get"].references_global("#map.foldVoid"));
    assert!(v.definitions()["#map.lookup"].references_global("Some"));
    assert!(v.definitions()["#map.lookup"].references_global("None"));
    assert!(v.definitions()["read"].references_global("#map.probe"));
    assert!(v.definitions()["update"].references_global("#map.probe"));
    assert_eq!(
        v.host_layouts()["#map.replace"],
        [false, false, false, false, false, true, true]
    );
    assert!(v.definitions()["read"].references_global("#map.lookup"));
    assert!(v.definitions()["update"].references_global("#map.replace"));
    assert!(v.definitions()["update"].references_global("#map.get"));
}

#[test]
fn dynamic_map_reads_evaluate_the_key_once_and_skip_the_manifest() {
    let src = r#"make = (name : Text) => drv { name = name, system = "os", builder = "x", args = [] }
manifest : Drv -> List Text
manifest = d => ["a", "b"]
key : Drv -> Text
key = d => "a"
main : Packages (manifest (make "index")) -> { default : Drv }
main = p => {
  updated = override p { a = p.b };
  { default = \{ Some value => value; None => p.a; } updated[key (make "key")] }
}"#;
    for (key, want) in [("a", "b"), ("missing", "a")] {
        let src = src.replace(r#"d => "a""#, &format!("d => \"{key}\""));
        let v = verify(naktam_db::compile(src, vec!["a".into(), "b".into()]).unwrap()).unwrap();
        let graph = naktam_eval::graph(&v).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].name, "key");
        assert_eq!(
            graph.outputs["default"],
            naktam_eval::Ref::Input(want.into())
        );
    }
}

#[test]
fn abstract_projections_use_restriction_and_checked_transport() {
    let src = r#"family : Nat -> Type
family = \{ NatZero => Nat; NatSucc n => Bool; }
get : {s : Schema} -> (n : Nat) -> ?{HasField s "v" (family n)} -> Record s -> family n
get = n => r => r.v
added : {s : Schema} -> ?{Missing s "v"} -> Record s -> Nat
added = r => (insert "v" 3 r).v
ok : get 0 { v = 2 } === 2
ok = Refl
more : added {} === 3
more = Refl
main = get 0 { v = 2 } + added {}"#;
    let v = checked(src).unwrap();
    assert!(v.definitions()["get"].references_global("#row.narrow"));
    assert!(v.definitions()["#row.narrow"].references_global("transport"));
    assert!(v.definitions()["added"].references_global("#row.copy"));
    assert!(v.definitions()["#row.narrow"].references_global("#row.copy"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "5");
}

#[test]
fn insert_relabels_a_singleton_without_resizing_its_field() {
    let src = r#"put : {s : Schema} -> (key : Text) -> ?{Missing s key} -> Record s -> Record (extend key Nat s)
put = key => r => insert key 7 r
ok : 2 === 2
ok = Refl
base = insert "proof" ok { value = 4 }
proof : 2 === 2
proof = base.proof
result = put "count" base
same : result.count === 7
same = Refl
main = result.count + result.value"#;
    let v = checked(src).unwrap();
    assert!(v.definitions()["extend"].references_global("#row.union"));
    assert!(v.definitions()["#row.insert"].references_global("#row.overlay"));
    assert!(v.definitions()["#row.insert"].references_global("#row.copy"));
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "11");
    assert!(checked(&src.replace("put \"count\" base", "put \"value\" base")).is_err());
}

#[test]
fn inserted_fields_remain_lazy_when_selecting_a_different_output() {
    let src = r#"make = (name : Text) => drv { name = name, system = "os", builder = "x", args = [] }
main = insert "extra" (make "inserted") { default = make "original" }"#;
    let v = checked(src).unwrap();
    for (key, name) in [("default", "original"), ("extra", "inserted")] {
        let graph = naktam_eval::selected_graph(&v, key).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].name, name);
        assert_eq!(graph.outputs[key], naktam_eval::Ref::Node(0));
    }
}

#[test]
fn record_policy_uses_one_overlay_in_conversion_and_execution() {
    let src = r#"base = { a = 1, b = "text" }
more = merge base { c = 2 }
patch = { a = 4 }
updated = override more patch
result = overlay updated { b = True }
same : result === { a = 4, b = True, c = 2 }
same = Refl
main = result"#;
    let v = checked(src).unwrap();
    for op in ["#row.merge", "#row.override"] {
        assert!(v.definitions()[op].references_global("#row.overlay"));
    }
    assert!(v.definitions()["#row.override"].references_global("transport"));
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ a = 4, b = True, c = 2 }"
    );
    for bad in [
        "main = merge { a = 1 } { a = 2 }",
        "patch = { a = True }\nmain = override { a = 1 } patch",
        "patch = { d = 4 }\nmain = override { a = 1 } patch",
    ] {
        assert!(checked(bad).is_err());
    }
}

#[test]
fn beta_delta_iota_zeta_and_alpha_conversion() {
    let src = r#"
Alias : Type
Alias = Nat
f : Alias -> Nat
f = x => { y = x + 1; y * 2 }
apply : {a : Type} -> (a -> a) -> a -> a
apply = g => x => g x
p : apply f 2 === 6
p = Refl
q : ((x : Nat) => x + 0) === ((y : Nat) => y)
q = Refl
r : foldList (v => acc => v + acc) 0 [1,2,3] === 6
r = Refl
choose : Bool -> Nat
choose = \{ True => 1; False => 2; }
s : choose (3 == 4) === 2
s = Refl
main = apply f 2
"#;
    assert_eq!(eval(src), "6");
    assert!(checked(&src.replace("f 2 === 6", "f 2 === 7")).is_err());
}
#[test]
fn general_eliminators_and_structural_definitions() {
    assert_eq!(
        eval(include_str!("../../../tests/tree.nk")),
        "[15, 3, 3, 4]"
    );
    let src = r#"Vec : Type -> Nat -> Type
Vec ::= {
 Nil : {a : Type} -> Vec a 0;
 Cons : {a : Type} -> {n : Nat} -> a -> Vec a n -> Vec a (n + 1);
}
xs = Cons 5 (Cons 3 Nil)
len : {a : Type} -> {n : Nat} -> Vec a n -> Nat
len = xs => n
count = foldVec 0 (x => acc => acc + 1) xs
p : count === 2
p = Refl
length : {a : Type} -> {n : Nat} -> Vec a n -> Nat
length = \{ Nil => 0; Cons x tail => 1 + length tail; }
main = [len xs, count, length xs]"#;
    assert_eq!(eval(src), "[2, 2, 2]");
}
#[test]
fn reject_bad_induction_coverage_and_escaping_locals() {
    let prefix = "Tree ::= Leaf Nat | Node Tree Tree\nf : Tree -> Nat\n";
    for rhs in [
        r"f = \{ Leaf x => x; Node (Leaf n) _ => n; }",
        r"f = \{ Leaf x => x; Node x x => 0; }",
        r"f = \{ Leaf x => x; Node (Some n) _ => 0; _ => 1; }",
    ] {
        assert!(checked(&format!("{prefix}{rhs}")).is_err(), "{rhs}");
    }
    for src in [
        "Bad ::= Roll (Bad -> Nat)",
        "Bad ::= { Roll : Nat -> Bool; }",
        "x : Type\nx = Type",
        "id : {a : Type} -> a -> a\nid = x => x\nmain = id Type",
        "x : Nat\nx = evidence",
        "x : Nat\nx = Refl",
        "x : 1 > 2\nx = evidence",
        "x : 1 === 2\nx = ?",
        "main = { x = ?; 1 }",
        "main = []",
        "main = None",
        "main = [Nat]",
        "main = { field = Type }",
        "main = (x => 1) evidence",
        "main = (x => x + 1) Refl",
        "x : ?{Nat} -> Nat\nx = 1",
        "main = (x => x x) (y => y)",
        "main = 10 / (2 - 2)",
        "p : Sigma Nat (n => n === 1)\np = Pair 2 Refl",
        "f : {a : Type} -> a -> a\nf = x => 1",
        "main = { first = 1, second = first }",
    ] {
        assert!(checked(src).is_err(), "accepted: {src}");
    }
}

#[test]
fn recursion_requires_a_signature_and_structural_decrease() {
    let data = "Tree ::= Leaf Nat | Node Tree Tree\n";
    let def = r"f = \{ Leaf x => x; Node l r => f l; }";
    let src = format!("{data}f : Tree -> Nat\n{def}\nmain = f (Node (Leaf 5) (Leaf 7))");
    assert_eq!(eval(&src), "5");
    let err = checked(&format!("{data}{def}")).unwrap_err();
    assert!(err.to_string().contains("requires a signature"), "{err}");
    for call in ["f (Node l r)", "{ l = Node l r; f l }", "{ g = f; g l }"] {
        let err = checked(&src.replace("f l;", &format!("{call};"))).unwrap_err();
        assert!(err.to_string().contains("does not decrease"), "{err}");
    }
    for src in ["x : Nat\nx = x", "f : Nat -> Nat\nf = x => f x"] {
        let err = checked(src).unwrap_err();
        assert!(err.to_string().contains("matching lambda"), "{err}");
    }
    // A signature doesn't put a sibling in scope for mutual recursion.
    let err = checked("f : Nat\ng : Nat\nf = g\ng = f").unwrap_err();
    assert!(err.to_string().contains("Unknown identifier `g`"), "{err}");
}

#[test]
fn shadowed_names_do_not_trigger_recursion() {
    let src = r"id : {id : Type} -> id -> id
id = (x : id) => x
get : Option Nat -> Nat
get = \{ None => 0; Some get => get; }
f = f => f
n = { local : {n : Type} -> n -> n = (x : n) => x; n : Nat = local 2; n }
main = id (get (Some (f n)))";
    assert_eq!(eval(src), "2");
}
#[test]
fn reusable_specs_and_overrides_preserve_context() {
    let source = r#"main = pkgs => {
       deps = override pkgs { hello = pkgs.other };
       spec = { name = "base", builder = pkgs.shell.out, system = "x86_64-linux", args = ["-c", "true"], env = { GREETER = "${deps.hello.out}/bin/hello" } };
       first = package (override spec { name = "first" });
       second = drv (override spec { name = "second", env = { GREETER = first.out } });
       { default = second, first = first }
    }"#;
    let run = |s: &str| {
        verify(naktam_db::compile(
            s.into(),
            vec!["hello".into(), "other".into(), "shell".into()],
        )?)
    };
    let graph = naktam_nix::lower(&run(source).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    assert_eq!(graph.nodes[0].name, "first");
    assert!(
        matches!(&graph.nodes[0].env["GREETER"][1],naktam_eval::Part::Output(naktam_eval::Ref::Input(n)) if n=="other")
    );
    assert!(matches!(
        &graph.nodes[1].env["GREETER"][0],
        naktam_eval::Part::Output(naktam_eval::Ref::Node(0))
    ));
    for s in [
        source.replace("hello =", "missing ="),
        source.replace("pkgs.other", "1"),
        source.replace("GREETER", "builder"),
        source.replace("first.out", "1"),
        source.replace("name = \"first\"", "newName = \"first\""),
    ] {
        assert!(run(&s).is_err(), "{s}");
    }
}

#[test]
fn shared_records_and_captured_bindings_survive_independent_updates() {
    let src = r#"
base = { name = "base", flags = ["cc"] }
rename = (name : Text) => {
  plan = override base { name = name };
  (suffix : Text) => "${plan.name}:${suffix}"
}
main = {
  a = rename "one";
  b = rename "two";
  [a "first", b "second", a "last", base.name]
}"#;
    assert_eq!(
        eval(src),
        r#"["one:first", "two:second", "one:last", "base"]"#
    );
}

#[test]
fn selected_graph_shares_bindings_and_skips_replaced_and_unrelated_recipes() {
    use naktam_eval::{Part, Ref, selected_graph};
    let program = checked(
        r#"
make = (label : Text) => drv { name = label, system = "x", builder = "x", args = [] }
unused = make "unused"
collection = (arg : Drv) => {
  dep = make "dep";
  left = { lib = dep, app = make "replaced" };
  right = { app = drv { name = "app", system = "x", builder = left.lib.out,
    args = [dep.out, left.lib.out], env = { LIB = dep.out } } };
  insert "other" (make "other") (overlay left right)
}
main = {
  pkgs = collection (make "arg");
  merge pkgs { default = pkgs.app }
}
"#,
    )
    .unwrap();
    let all = naktam_eval::graph(&program).unwrap();
    assert_eq!(all.nodes.len(), 6);
    for name in ["app", "default"] {
        let graph = selected_graph(&program, name).unwrap();
        assert_eq!(graph.outputs.len(), 1);
        assert_eq!(graph.outputs[name], Ref::Node(1));
        assert_eq!(graph.nodes.len(), 2);
        assert_eq!(graph.nodes[0].name, "dep");
        let app = &graph.nodes[1];
        assert_eq!(app.name, "app");
        let dep = vec![Part::Output(Ref::Node(0))];
        assert_eq!(app.builder, dep);
        assert_eq!(app.env["LIB"], dep);
        assert_eq!(app.args, [dep.clone(), dep]);
    }
    let other = selected_graph(&program, "other").unwrap();
    assert_eq!(other.nodes.len(), 1);
    assert_eq!(other.nodes[0].name, "other");
}

#[test]
fn derived_motives_use_indices_checked_in_the_constructor_scope() {
    let src = r#"
Size : Nat -> Type
Size ::= { Mk : (n : Nat) -> Size (n / 2); }
size : {n : Nat} -> Size n -> Nat
size = recSize (n => s => Nat) (x => x / 2)
p : size (Mk 8) === 4
p = Refl
main = size (Mk 8)
"#;
    assert_eq!(eval(src), "4");
    assert!(checked(&src.replace("n / 2", "n / 0")).is_err());
}

#[test]
fn compact_inductives_match_literals_in_conversion_and_execution() {
    let src = include_str!("../../../tests/compact.nk");
    let v = checked(src).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&v).unwrap(),
        "{ answers = [6, 7, 0, 32, 12], count = [2, 1, 0], suffixes = [[2, 3], [3], []] }"
    );
    for name in ["foldNat", "foldList", "listCons"] {
        assert!(v.definitions().contains_key(name));
    }
    for name in [
        "iterNat",
        "iterList",
        "recNat",
        "recList",
        "inductNat",
        "inductList",
    ] {
        assert!(v.recursors().contains_key(name));
    }
    for bad in [
        src.replace("countdown n)", "countdown (NatSucc n))"),
        src.replace("x + sum xs", "x + sum (ListCons x xs)"),
        src.replace("NatZero => 0; ", ""),
        src.replace("ListNil => 0; ", ""),
        src.replace("pick [3, 5] === 7", "pick [3, 5] === 0"),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}

#[test]
fn compact_elimination_is_stack_safe_and_proof_elimination_is_erased() {
    assert_eq!(
        eval(r"main = foldNat 0 (n => acc => acc + 1) 10000"),
        "10000"
    );
    assert_eq!(
        eval(
            "main = inductNat (n => n === n) Refl (n => ih => Refl) 1000000000000000000000000000000"
        ),
        "<erased>"
    );
    assert_eq!(
        eval(r"main = \{ NatZero => 0; NatSucc n => n; } 1000000000000000000000000000000"),
        "999999999999999999999999999999"
    );
}

#[test]
fn dependent_pairs_are_checked_library_data_at_each_sort() {
    let source = include_str!("../../../tests/pairs.nk");
    let verified = checked(source).unwrap();
    assert_eq!(
        naktam_eval::evaluate(&verified).unwrap(),
        r#"{ both = Pair <erased> <erased>, item = 9, name = "ok", number = 7, proof = <erased> }"#
    );
    assert!(verified.types.values().all(|ty| !ty.contains("#sort.")));
    assert_eq!(verified.types["positive"], "Sigma Nat (n => n > 0)");
    assert_eq!(verified.types["q"], "fst both = fst both");
    assert!(
        naktam_verify::prelude_names()
            .iter()
            .all(|n| !n.starts_with('#'))
    );
    for bad in [
        source.replace("Pair 1 (One", "Pair 2 (One"),
        source.replace("certify 7", "certify 0"),
        source.replace("Pair 1 (One 9)", "certify 1"),
        source.replace("Sigma (1 === 1) (h => Text)", "Sigma (1 === 0) (h => Text)"),
        source.replace("Sigma Nat (n => Vec n)", "Sigma Nat (n => Type)"),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}

#[test]
fn checked_build_adapters_normalize_optional_fields_and_preserve_sharing() {
    let src = r#"
base = { name = "base", system = "os", builder = "cmd", args = ["run"] }
plain = package base
fixed = drv (merge base { sha256 = "digest" })
vars = { FROM = plain.out, EXTRA = "ok" }
withEnv = package (merge base { env = vars })
both = drv (merge base { env = vars, sha256 = "digest" })
main = { a = plain, b = fixed, c = withEnv, d = both }"#;
    let v = checked(src).unwrap();
    for (name, adapter) in [
        ("plain", "#nix.plain"),
        ("fixed", "#nix.fixed"),
        ("withEnv", "#nix.environment"),
        ("both", "#nix.fixedEnvironment"),
    ] {
        assert!(v.definitions()[name].references_global(adapter));
        assert!(!v.definitions()[name].references_global("#nix.node"));
        assert!(v.definitions()[adapter].references_global("#nix.node"));
    }
    let graph = naktam_eval::graph(&v).unwrap();
    assert_eq!(graph.nodes.len(), 4);
    for (i, d) in graph.nodes.iter().enumerate() {
        assert_eq!(d.name, "base");
        assert_eq!(d.system, "os");
        assert_eq!(d.builder, [naktam_eval::Part::Literal("cmd".into())]);
        assert_eq!(d.args, [vec![naktam_eval::Part::Literal("run".into())]]);
        assert_eq!(d.sha256.as_deref(), (i % 2 == 1).then_some("digest"));
        assert_eq!(d.env.is_empty(), i < 2);
        if i >= 2 {
            assert_eq!(
                d.env["FROM"],
                [naktam_eval::Part::Output(naktam_eval::Ref::Node(0))]
            );
        }
    }
    for key in [
        "__internal",
        "__",
        "outputHashMode",
        "outputs",
        "passAsFile",
        "name",
        "structuredAttrs",
    ] {
        let err = checked(&src.replace("EXTRA", key)).unwrap_err().to_string();
        assert!(
            err.contains(&format!("reserved environment variable `{key}`")),
            "{err}"
        );
        assert!(!err.contains("#nix"), "{err}");
    }
    // Only the double underscore rule is a prefix ban. The other reserved
    // names must match exactly, in both directions.
    for key in ["_internal", "more__", "nameSuffix", "nam"] {
        checked(&src.replace("EXTRA", key)).unwrap();
    }
    for (input, detail) in [
        (
            src.replace(", builder = \"cmd\"", ""),
            "missing derivation field `builder`",
        ),
        (
            src.replace("args =", "oops = 0, args ="),
            "unexpected derivation field `oops`",
        ),
    ] {
        let err = checked(&input).unwrap_err().to_string();
        assert!(err.contains(detail), "{err}");
    }
    for bad in [
        src.replace("EXTRA = \"ok\"", "EXTRA = 1"),
        src.replace("env = vars", "env = True"),
        src.replace("args =", "anything ="),
    ] {
        assert!(checked(&bad).is_err(), "{bad}");
    }
}
