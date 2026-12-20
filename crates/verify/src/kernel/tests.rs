//! Mutate a successful elaboration, leaving the source untouched. A pass that
//! reparses the source or trusts the original inferred judgments would pass it.
use super::*;

fn reject(src: &str, change: impl FnOnce(&mut Checker), message: &str) {
    let p = Program {
        export_refs: vec![],
        items: naktam_syntax::parse(src).unwrap().items,
        types: BTreeMap::new(),
        constructors: BTreeMap::new(),
        keys: vec![],
    };
    let mut core = Checker::default();
    core.prelude();
    let (before, after) = (Kernel::new(&core), Kernel::new(&core));
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    before.recheck(&p, &core).unwrap();
    change(&mut core);
    let d = after.recheck(&p, &core).expect_err(src);
    assert!(d.span.is_some() && d.message.contains(message), "{d:?}");
}

fn replace(src: &str, term: Term, message: &str) {
    reject(
        src,
        |core| {
            core.defs.insert("main".into(), term);
        },
        message,
    );
}

#[test]
fn checks_inserted_arguments_before_computing_the_result() {
    let src = "ignore : {a : Type} -> a -> Nat\nignore = x => 0\nmain = ignore 1";
    replace(
        src,
        call("ignore", [c("Bool"), Nat(1u8.into())]),
        "expected Bool",
    );
    replace(src, call("ignore", [c("Type"), c("Nat")]), "found #Kind");
    replace(src, call("ignore", [c("Nat")]), "expected Nat");
}

#[test]
fn evidence_is_replayed_in_the_actual_scope() {
    let src = "f : (x : Nat) -> ?{x > 0} -> Nat\nf = x => x\nmain = f 1";
    replace(
        src,
        call("f", [Nat(0u8.into()), c("#proof")]),
        "cannot establish evidence",
    );
    replace("main = 1", c("#proof"), "cannot establish evidence");
    replace(
        "main = 1",
        call("/", [Nat(1u8.into()), Nat(0u8.into())]),
        "cannot establish evidence",
    );
    reject(
        "x = 1\np : x === 1\np = Refl",
        |core| {
            core.defs.insert("x".into(), Nat(2u8.into()));
            // Keep the reference to x rather than the old normalized type.
            core.globals.get_mut("p").unwrap().ty = core.signatures["p"].clone();
        },
        "cannot establish evidence",
    );
}

#[test]
fn no_forward_definitions_or_elaborator_solutions() {
    replace("main = 1\nlater = 1", c("later"), "unknown constant");
    replace("main = 1", Local(1, "x".into()), "open definition");
    reject(
        "main = 1",
        |core| {
            core.solutions.insert(1, Nat(1u8.into()));
            core.defs.insert("main".into(), Meta(1));
        },
        "open definition",
    );
}

#[test]
fn checks_signatures_ascriptions_and_unused_lets() {
    reject(
        "main : Nat\nmain = 1",
        |core| {
            core.globals.get_mut("main").unwrap().ty = c("Bool");
            core.defs.insert("main".into(), c("True"));
        },
        "expected Nat",
    );
    replace("main = 1", c("True").annotated(c("Nat")), "found Bool");
    let discard = Lam(1, "x".into(), Box::new(Nat(1u8.into())));
    replace("main = 1", discard.app(c("#hole")), "unknown constant");
}

#[test]
fn checks_hidden_pattern_layout_coverage_and_branch_bodies() {
    let src = r"f : Option Nat -> Nat
f = \{ None => 0; Some x => x; }";
    let corrupt = |edit: fn(&mut Vec<(Pattern, Term)>), msg| {
        reject(
            src,
            |core| {
                let Case(arms) = core.defs.get_mut("f").unwrap() else {
                    unreachable!()
                };
                edit(arms);
            },
            msg,
        )
    };
    corrupt(
        |arms| arms[1].0.args[0].name = "#index".into(),
        "incorrect pattern layout",
    );
    corrupt(
        |arms| {
            arms.pop();
        },
        "non-exhaustive",
    );
    corrupt(|arms| arms[1].1 = c("True"), "missing pattern binder");
    corrupt(|arms| arms[0].1 = c("True"), "found Bool");
}

#[test]
fn rechecks_decrease_on_the_executable_body() {
    replace("main = 1", c("main"), "missing signature");
    let src = r"D ::= Z | S D
f : D -> Nat
f = \{ Z => 0; S x => 1; }";
    reject(
        src,
        |core| {
            let Case(arms) = core.defs.get_mut("f").unwrap() else {
                unreachable!()
            };
            arms[0].1 = call("f", [c("Z")]);
        },
        "does not decrease",
    );
}

#[test]
fn entry_uses_the_actual_input_set_and_package_evidence() {
    let src = "main = pkgs => 1";
    reject(
        src,
        |core| core.entry = Some(call("main", [c("True")])),
        "invalid entry",
    );
    reject(
        src,
        |core| {
            let Lam(i, name, body) = core.defs.get_mut("main").unwrap() else {
                unreachable!()
            };
            **body = Proj(Box::new(Local(*i, name.clone())), "absent".into());
        },
        "cannot establish evidence",
    );
    replace(
        "main = 1",
        call("drv", [Record(Fields::new())]),
        "drv requires name",
    );
}

#[test]
fn recursor_metadata_must_match_constructor_fields() {
    reject(
        "Tree ::= Leaf Nat | Node Tree Tree",
        |core| {
            core.recursors.get_mut("foldTree").unwrap().branches[0]
                .1
                .push(0);
        },
        "incorrect layout for `foldTree`",
    );
}

#[test]
fn transport_checks_the_witness_and_payload_even_when_the_result_is_constant() {
    let family = Lam(1, "k".into(), Box::new(c("Nat")));
    let transfer = |y: u8, value: Term| {
        call(
            "transport",
            [
                c("Nat"),
                Nat(1u8.into()),
                Nat(y.into()),
                family.clone(),
                c("#proof"),
                value,
            ],
        )
    };
    replace(
        "main = 7",
        transfer(2, Nat(7u8.into())),
        "cannot establish evidence",
    );
    replace("main = 7", transfer(1, c("True")), "expected Nat");
    replace(
        "main = True",
        call("cast", [c("Nat"), c("Bool"), c("#proof"), Nat(0u8.into())]),
        "cannot establish evidence",
    );
}

#[test]
fn computed_manifests_are_reduced_again_during_replay() {
    reject(
        r#"tools = listCons "cc" ["ld"]
p : Requires ["ld", "cc"] tools
p = evidence"#,
        |core| {
            assert!(core.text_lists.borrow().contains_key("tools"));
            core.defs
                .insert("tools".into(), List(vec![Text("ld".into())]));
            core.globals.get_mut("p").unwrap().ty = core.signatures["p"].clone();
        },
        "cannot establish evidence",
    );
}

// The goal stays provable in each example. Replay must validate the particular
// derivation supplied, never repair a corrupt one by searching again.
#[test]
fn proof_replay_does_not_repeat_search() {
    use proof::Proof;
    let wrong = |src: &str, proof: Proof, error: &str| {
        reject(
            src,
            |core| {
                assert_eq!(core.certificates.len(), 1);
                *core.certificates.values_mut().next().unwrap() = proof;
            },
            error,
        );
    };
    let failure = "cannot establish evidence";
    wrong("p : 3 === 3\np = Refl", Proof::Compute, failure);
    wrong("main = 8 / 2", Proof::Local(0), failure);
    wrong("main = divide 8 2", Proof::Refl, failure);
    wrong(
        r#"p : Member "cc" ["ld", "cc"]
p = evidence"#,
        Proof::Member(0),
        failure,
    );
    wrong(
        r#"p : Requires ["cc", "ld"] ["cc", "ld"]
p = evidence"#,
        Proof::All(vec![Proof::Member(0)]),
        failure,
    );
    wrong(
        r#"f : {ks : List Text} -> ?{Requires ["cc", "ld"] ks} -> Packages ks -> Drv
f = p => p.cc"#,
        Proof::Element { local: 1, index: 1 },
        failure,
    );
    wrong(
        r#"f : {s : Schema} -> ?{HasField s "x" Nat} -> ?{HasField s "y" Nat} -> Record s -> Nat
f = r => r.x"#,
        Proof::Local(2),
        "invalid field certificate",
    );
    wrong(
        "f : (x : Nat) -> (y : Nat) -> (z : Nat) -> (x === y) -> (y === z) -> x === z\nf = x => y => z => xy => yz => evidence",
        Proof::Chain(vec![3]),
        failure,
    );
}

#[test]
fn missing_and_extra_guards_are_rejected_even_for_true_goals() {
    reject(
        "main = 8 / 2",
        |core| core.certificates.clear(),
        "cannot establish evidence",
    );
    replace(
        "main = 8 / 2",
        call("/", [Nat(8u8.into()), Nat(2u8.into())]),
        "cannot establish evidence",
    );
    replace(
        "main = 1",
        Nat(1u8.into()).guarded(vec![999]),
        "unused proof certificate",
    );
}
