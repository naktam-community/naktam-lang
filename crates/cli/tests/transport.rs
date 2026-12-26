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
fn exposing_a_rewrite_result_substitutes_inferred_endpoints() {
    // The implicit endpoint of transport is solved as z inside the motive.
    // Applying the resulting function must replace it with y, not leave z free.
    let src = r#"move : (x : Nat) -> (y : Nat) -> (h : x === y) -> transport (k => Nat) h x === x
move = x => y => h => rewrite
  (z => (eq : x === z) -> transport (k => Nat) eq x === x) h (eq => Refl) h
main = move 3 3 Refl"#;
    checked(src).unwrap();
    reject(&src.replace("h x === x", "h x === y"), "Type mismatch");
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
    let definitions = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
build = (name : Text) => B.allocate evidence { name = name, system = "x86_64-linux", builder = "/bin/sh", args = [] }
eq : build "index" === build "index"
eq = Refl"#;
    for body in [
        r#"main = pure { default = transport (d => Object.ProducerRef) eq (build "payload") }"#,
        r#"move = transport (d => Object.ProducerRef) eq
main = pure { default = move (build "payload") }"#,
    ] {
        let v = checked(&format!("{definitions}\n{body}")).unwrap();
        for graph in [
            naktam_eval::graph(&v),
            naktam_eval::selected_graph(&v, "default"),
        ] {
            let graph = graph.unwrap();
            assert_eq!(graph.nodes.len(), 1);
            assert_eq!(graph.nodes[0].name, "payload");
            assert_eq!(graph.outputs["default"], naktam_eval::Ref::Node(0));
        }
    }
}

const TAGGED: &str = r"Tagged : Type -> Nat -> Type
Tagged ::= { Tag : @{a : Type} -> Nat -> a -> Tagged a 1; }
unpack : @{a : Type} -> Tagged a 1 -> a
unpack = \{ Tag _ x => x; }";

#[test]
fn type_index_transport_runs_the_raw_payload_without_a_wrapper_layout() {
    let v = checked(&format!("{TAGGED}\nmain = unpack (Tag 0 42)")).unwrap();
    assert!(!v.definitions()["unpack"].references_global("#subst"));
    assert_eq!(v.erased_prefix("unpack"), None);
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "42");
}

#[test]
fn type_index_transport_preserves_shared_named_outputs() {
    use naktam_eval::{Export, Ref};
    let body = r#"lib = B.allocate evidence { name = "library", system = "os", builder = "x", args = [], outputs = ["out", "dev"] }
main = pure { producer = lib, headers = unpack (Tag 0 (output lib "dev")) }"#;
    let v = checked(&format!(
        r#"!{{ B = "Std/Build.nk" }}
{TAGGED}
{body}"#
    ))
    .unwrap();
    let full = naktam_eval::graph(&v).unwrap();
    assert_eq!(full.outputs["producer"], Ref::Node(0));
    for graph in [full, naktam_eval::selected_graph(&v, "headers").unwrap()] {
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(
            graph.outputs["headers"],
            Export::Selected {
                drv: Ref::Node(0),
                name: "dev".into(),
            }
        );
    }
}

#[test]
fn ordinary_forwarders_do_not_erase_eager_arguments() {
    let v = checked(
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
build = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "x", args = [] }
keep : Object.ProducerRef -> Object.ProducerRef -> Object.ProducerRef
keep = ignored => payload => cast Refl payload
main = pure { default = keep (build "ordinary") (build "payload") }"#,
    )
    .unwrap();
    assert_eq!(v.erased_prefix("keep"), None);
    let graph = naktam_eval::graph(&v).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    assert_eq!(graph.nodes[0].name, "ordinary");
    assert_eq!(graph.nodes[1].name, "payload");
    assert_eq!(graph.outputs["default"], naktam_eval::Ref::Node(1));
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
        assert!(v.erased_prefix(op).is_some());
    }
    for (name, body) in v.definitions() {
        assert!(!body.references_global("#subst"), "{name}");
    }
    assert!(
        !naktam_verify::prelude_names()
            .iter()
            .any(|n| n == "subst" || n == "#subst")
    );
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "8");
    reject("main = subst Refl (x => Nat) 1", "Unknown identifier");
}
