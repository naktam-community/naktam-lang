use anyhow::Result;
use naktam_verify::{Verified, verify};

fn checked(s: &str) -> Result<Verified> {
    verify(naktam_db::compile(s.into(), vec![])?)
}
fn eval(s: &str) -> String {
    naktam_eval::evaluate(&checked(s).unwrap()).unwrap()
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
