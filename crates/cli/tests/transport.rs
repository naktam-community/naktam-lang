//! Equality elimination must preserve types during conversion and erase only
//! after verification. In particular, a local witness is not a reduction rule.
use naktam_verify::{Verified, diagnostics, verify};

fn checked(src: &str) -> anyhow::Result<Verified> {
    verify(naktam_db::compile(src.into(), vec![]).unwrap())
}

fn eval(src: &str) -> String {
    naktam_eval::evaluate(&checked(src).unwrap()).unwrap()
}

fn reject(src: &str, expected: &str) {
    let errors = diagnostics(checked(src).expect_err(src));
    assert!(
        errors
            .iter()
            .any(|e| e.span.is_some() && e.message.contains(expected)),
        "{src}\n{errors:?}"
    );
}

#[test]
fn reindexes_vectors_by_transport_or_by_type_congruence() {
    let src = include_str!("../../../tests/transport.nk");
    assert_eq!(eval(src), "7");
    let via_cast = src.replace("transport (Vec a) eq xs", "cast (congType (Vec a) eq) xs");
    assert_eq!(eval(&via_cast), "7");
    for wrong in [
        "xs",
        "transport (Vec a) (sym eq) xs",
        "transport (Vec Bool) eq xs",
    ] {
        reject(
            &src.replace("transport (Vec a) eq xs", wrong),
            "Type mismatch",
        );
    }
}

#[test]
fn composes_congruence_with_symmetry_transitivity_and_rewriting() {
    let src = r#"shift : (x : Nat) -> (y : Nat) -> (z : Nat) -> (x === y) -> (z === y) -> (x + 1 > 0) -> z + 1 > 0
shift = x => y => z => xy => zy => h => {
  xz = trans xy (sym zy);
  lifted = cong (n => n + 1) xz;
  rewrite (n => n > 0) lifted h
}
ok : 9 > 0
ok = shift 8 (4 + 4) 8 Refl Refl evidence
main = ok"#;
    assert_eq!(eval(src), "<erased>");
    reject(&src.replace("(sym zy)", "zy"), "Type mismatch");
    reject(&src.replace("lifted h", "(sym lifted) h"), "Type mismatch");
    reject(&src.replace("n => n > 0", "n => Nat"), "Type mismatch");
    reject(&src.replace("n => n + 1", "n => n + 2"), "Type mismatch");
}

#[test]
fn erased_witnesses_do_not_make_neutral_transports_compute() {
    let src = r#"move : (x : Nat) -> (y : Nat) -> (x === y) -> Nat
move = x => y => xy => transport (k => Nat) xy 5
ok : move 2 (1 + 1) Refl === 5
ok = Refl
main = move 2 2 Refl"#;
    assert_eq!(eval(src), "5");
    // The equality argument inside the type is synthesized as #proof.
    let bad = format!(
        "{src}\nbad : (x : Nat) -> (y : Nat) -> (x === y) -> move x y evidence === 5\nbad = x => y => h => Refl"
    );
    reject(&bad, "cannot establish evidence");
    reject(
        &src.replace("move 2 2 Refl", "move 2 3 Refl"),
        "cannot establish evidence",
    );
}

#[test]
fn casts_and_transports_preserve_functions_and_partial_applications() {
    let src = r#"eqFn : ((x : Nat) -> Nat) === ((y : Nat) -> Nat)
eqFn = Refl
one : 1 === 1
one = Refl
inc = (n : Nat) => n + 1
move = transport (i => Nat -> Nat) one
p : cast eqFn inc 3 === 4
p = Refl
q : transport (i => Nat -> Nat) one inc 5 === 6
q = Refl
main = [cast eqFn inc 3, move inc 4, transport (i => Nat -> Nat) one inc 5, cast Refl 7]"#;
    assert_eq!(eval(src), "[4, 5, 6, 7]");
    reject("main : Bool\nmain = cast Refl 1", "Type mismatch");
    reject("main = cast True 1", "Type mismatch");
    reject("main = cast Refl Nat", "Type mismatch");
    reject(
        "main = transport (k => k > 0) Refl evidence",
        "Type mismatch",
    );
}

#[test]
fn inferred_indices_do_not_create_derivations_at_runtime() {
    let src = r#"build = (name : Text) => drv { name = name, system = "x86_64-linux", builder = "/bin/sh", args = [] }
eq : build "index" === build "index"
eq = Refl
main = { default = transport (d => Drv) eq (build "payload") }"#;
    let graph = naktam_eval::graph(&checked(src).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].name, "payload");
    assert_eq!(graph.outputs["default"], naktam_eval::Ref::Node(0));
}

#[test]
fn public_equality_operations_are_checked_wrappers_not_postulates() {
    let src = r#"subst = x => x
same : 3 === 3
same = Refl
proof : 3 > 0
proof = evidence
p : rewrite (n => n > 0) same proof === proof
p = Refl
main = subst (cast Refl (transport (n => Nat) same 8))"#;
    let v = checked(src).unwrap();
    for op in ["transport", "rewrite", "cast"] {
        assert!(v.definitions()[op].references_global("#subst"));
    }
    assert!(
        !naktam_verify::prelude_names()
            .iter()
            .any(|n| n == "subst" || n == "#subst")
    );
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "8");
    reject("main = subst Refl (x => Nat) 1", "Unknown identifier");
}
