//! Mutate a successful elaboration, leaving the source untouched. A pass that
//! reparses the source or trusts the original inferred judgments would pass it.
use super::*;

fn reject(src: &str, change: impl FnOnce(&mut Checker), message: &str) {
    reject_core(src, false, change, message)
}

// Keep the original pattern representation for mutation tests of the
// compatibility path even when the elaborator could now eliminate it.
fn reject_core(src: &str, keep_matches: bool, change: impl FnOnce(&mut Checker), message: &str) {
    let p = Program {
        export_refs: vec![],
        items: naktam_syntax::parse(src).unwrap().items,
        types: BTreeMap::new(),
        constructors: BTreeMap::new(),
        keys: vec![],
    };
    let mut core = Checker::default();
    core.prelude();
    core.keep_matches = keep_matches;
    let (before, after) = (Kernel::compat(&core), Kernel::compat(&core));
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
fn specializes_hidden_products_and_literal_domains_before_checking_arguments() {
    let src = r#"
Result : Bool -> Type
Result = \{ False => Nat; True => Nat -> Nat; }
choose : (b : Bool) -> Result b
choose = \{ False => 0; True => n => n; }
Inputs : Bool -> Type
Inputs = \{ False => Nat; True => { values : List Nat, f : Nat -> Nat }; }
take : (b : Bool) -> Inputs b -> Nat
take = \{ False => n => n; True => r => r.f 7; }
main = choose True (take True { values = [], f = choose True })
"#;
    replace(src, call("choose", [c("True"), c("False")]), "expected Nat");
    replace(
        src,
        call("choose", [c("False"), Nat(0u8.into())]),
        "not a function",
    );
    let bad = Record(Fields::from([
        ("values".into(), List(vec![c("True")])),
        ("f".into(), call("choose", [c("True")])),
    ]));
    replace(src, call("take", [c("True"), bad]), "expected Nat");
}

#[test]
fn exhausted_unfolding_cannot_resize_a_declared_or_inferred_field() {
    let mut src = String::from("U0 = Type\n");
    for i in 1..=110 {
        src.push_str(&format!("U{i} = U{}\n", i - 1));
    }
    src.push_str("ignore : U110 -> Nat\nignore = t => 1\nmain = 1");
    let field = |ty| Fields::from([("u".into(), ty)]);
    replace(
        &src,
        call("Record", [Row(field(c("U110")))]),
        "expected a small type",
    );
    reject(
        &src,
        |core| {
            let Lam(i, name, body) = core.defs.get_mut("ignore").unwrap() else {
                panic!()
            };
            let value = Record(field(Local(*i, name.clone())));
            **body = Lam(*i + 1, "unused".into(), body.clone()).app(value);
        },
        "large record field",
    );
}

#[test]
fn comparison_and_interpolation_require_typed_applications() {
    for op in ["==", "!=", "#concat", "#nix.hasPrefix"] {
        replace(
            "main = True",
            call(op, [c("True"), c("True")]),
            "unknown or malformed primitive",
        );
    }
    replace(
        "main = True",
        call(
            "#cmp.list",
            [
                c("Nat"),
                c("#cmp.text").app(c("#cmp.hasPrefix")),
                List(vec![]),
                List(vec![]),
            ],
        ),
        "expected Nat",
    );
    replace(
        "main = True",
        call("#cmp.nat", [Text("a".into()), Text("a".into())]),
        "expected Nat",
    );
    replace(
        "main = True",
        call(
            "#cmp.text",
            [c("#cmp.nat"), Text("a".into()), Text("a".into())],
        ),
        "expected Text",
    );
    replace(
        "main = \"ok\"",
        call("#cmp.concat", [List(vec![Text("ok".into()), c("True")])]),
        "expected Text",
    );
}

#[test]
fn text_comparison_uses_the_checked_body_and_supplied_prefix_test() {
    let mut env = Checker::default();
    env.prelude();
    let compare = |prefix| call("#cmp.text", [prefix, Text("a".into()), Text("ab".into())]);
    let different = compare(c("#cmp.hasPrefix"));
    assert_eq!(env.nf(&different), c("False"));
    let always = Lam(
        env.id(),
        "x".into(),
        Box::new(Lam(env.id(), "y".into(), Box::new(c("True")))),
    );
    assert_eq!(env.nf(&compare(always)), c("True"));
    env.defs.remove("#cmp.text").unwrap();
    assert_eq!(env.nf(&different), different);
}

#[test]
fn natural_comparison_computes_from_the_checked_definition() {
    let mut env = Checker::default();
    env.prelude();
    let equal = call("#cmp.nat", [Nat(7u8.into()), Nat(7u8.into())]);
    assert_eq!(env.nf(&equal), c("True"));
    env.defs.remove("#cmp.nat").unwrap();
    assert_eq!(env.nf(&equal), equal);
}

#[test]
fn compact_comparison_checks_the_body_and_propagates_stuck_elements() {
    use naktam_core::compact::{LIST_COMPARE, list_comparison};
    let mut env = Checker::default();
    env.prelude();
    let compare = |eq, x, y| call(LIST_COMPARE, [c("Nat"), eq, List(vec![x]), List(vec![y])]);
    let n = Nat(1u8.into());
    let stuck = compare(
        env.nf(&c("#cmp.nat")),
        Local(env.id(), "x".into()),
        n.clone(),
    );
    assert_eq!(env.nf(&stuck), stuck);
    // Only the library wrapper gets to skip a neutral comparator on a
    // length mismatch. The worker must still inspect the common prefix.
    let mut unequal = stuck.clone();
    let App(_, args) = &mut unequal else { panic!() };
    let List(rhs) = &mut args[3] else { panic!() };
    rhs.push(n.clone());
    let guarded = call("#cmp.list", args.clone());
    assert_eq!(env.nf(&unequal), unequal);
    assert_eq!(env.nf(&guarded), c("False"));
    let never = Lam(
        env.id(),
        "x".into(),
        Box::new(Lam(env.id(), "y".into(), Box::new(c("False")))),
    );
    assert_eq!(env.nf(&compare(never, n.clone(), n.clone())), c("False"));
    let body = env.defs.get_mut(LIST_COMPARE).unwrap();
    assert!(list_comparison(body));
    // A well-typed change to the nil/nil branch must disable the fast path.
    let Lam(_, _, rest) = body else { panic!() };
    let Lam(_, _, rest) = &mut **rest else {
        panic!()
    };
    let App(_, args) = &mut **rest else { panic!() };
    let App(_, right) = &mut args[2] else {
        panic!()
    };
    right[2] = c("False");
    assert!(!list_comparison(body));
    assert_eq!(env.nf(&compare(c("#cmp.nat"), n.clone(), n)), c("False"));
    // The guard also calls the worker, so its changed base case matters.
    let empty = call(
        "#cmp.list",
        [c("Nat"), c("#cmp.nat"), List(vec![]), List(vec![])],
    );
    assert_eq!(env.nf(&empty), c("False"));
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
        call("divide", [Nat(1u8.into()), Nat(0u8.into()), c("#proof")]),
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
fn replay_does_not_capture_an_endpoint_when_unfolding_a_global() {
    let src = "first : Nat -> Nat -> Nat\nfirst = a => b => a\np : (x : Nat) -> (y : Nat) -> first x y === x\np = x => y => Refl";
    reject(
        src,
        |core| {
            let Lam(_, _, body) = &core.defs["first"] else {
                panic!()
            };
            let Lam(capture, _, _) = &**body else {
                panic!()
            };
            let x = Local(*capture, "x".into());
            let y = Local(42, "y".into());
            let eq = call("=", [c("Nat"), call("first", [x, y.clone()]), y]);
            let ty = Pi(
                Mode::Explicit,
                *capture,
                "x".into(),
                Box::new(c("Nat")),
                Box::new(Pi(
                    Mode::Explicit,
                    42,
                    "y".into(),
                    Box::new(c("Nat")),
                    Box::new(eq),
                )),
            );
            core.signatures.insert("p".into(), ty.clone());
            core.globals.get_mut("p").unwrap().ty = ty;
        },
        "cannot establish evidence",
    );
}

#[test]
fn local_definitions_cannot_rewrite_the_expected_types_binders() {
    reject(
        "p : (x : Nat) -> x === x\np = x => Refl",
        |core| {
            let mut ty = core.signatures["p"].clone();
            let Pi(_, i, _, _, result) = &mut ty else {
                unreachable!()
            };
            let App(_, args) = &mut **result else {
                unreachable!()
            };
            args[2] = Nat(0u8.into());
            let body = core.defs["p"].clone();
            let block = Lam(*i, "zero".into(), Box::new(body)).app(Nat(0u8.into()));
            core.defs.insert("p".into(), block);
            core.signatures.insert("p".into(), ty.clone());
            core.globals.get_mut("p").unwrap().ty = ty;
        },
        "cannot establish evidence",
    );
}

#[test]
fn replay_checks_scope_before_opening_binders() {
    let src = "f : Nat -> Nat -> Nat\nf = x => y => x";
    for inner in [
        Lam(1, "y".into(), Box::new(Local(1, "y".into()))),
        Lam(0, "y".into(), Box::new(Local(1, "x".into()))),
        App(
            Box::new(Lam(2, "y".into(), Box::new(Local(1, "x".into())))),
            vec![],
        ),
    ] {
        reject(
            src,
            |core| {
                core.defs
                    .insert("f".into(), Lam(1, "x".into(), Box::new(inner)));
            },
            "open definition",
        );
    }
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
fn replay_owns_the_declaration_namespace_even_with_stale_frontend_maps() {
    let original = bundled("f : Nat\nf = 1\nD ::= C").unwrap();
    let mut core = Checker::default();
    core.prelude();
    let prelude = core.prelude_context();
    core.elaborate(&original);
    Kernel::compat(&prelude).recheck(&original, &core).unwrap();
    for (indices, error) in [
        (&[0, 0, 1][..], "duplicate or late signature"),
        (&[1, 0], "duplicate or late signature"),
        (&[0], "missing definition"),
        (&[0, 1, 1], "duplicate definition"),
        (&[2, 2], "duplicate definition"),
    ] {
        let mut p = original.clone();
        p.items = indices.iter().map(|&i| original.items[i].clone()).collect();
        let d = Kernel::compat(&prelude).recheck(&p, &core).unwrap_err();
        assert!(d.message.contains(error), "{d:?}");
    }
    for name in [
        "Nat",
        "Member",
        "True",
        "recNat",
        "cast",
        "#nix.node",
        "#proof",
        "#inputs",
        "#subst",
        "=",
        "+",
        "merge",
    ] {
        let mut p = original.clone();
        p.items = vec![original.items[1].clone()];
        let ItemKind::Def(n, _) = &mut p.items[0].kind else {
            unreachable!()
        };
        *n = name.into();
        core.global(name, c("Nat"), None);
        core.defs.insert(name.into(), Nat(1u8.into()));
        let d = Kernel::compat(&prelude).recheck(&p, &core).expect_err(name);
        assert!(
            d.message.contains("cannot redefine") || d.message.contains("reserved core name"),
            "{d:?}"
        );
    }
}

#[test]
fn opaque_interfaces_reserve_their_own_binder_identities() {
    let mut prelude = Checker::default();
    prelude.prelude();
    let mut k = Kernel::compat(&prelude);
    let sig = |i| {
        Pi(
            Mode::Explicit,
            i,
            "x".into(),
            Box::new(c("Nat")),
            Box::new(c("Nat")),
        )
    };
    let id = k.env.fresh.get() + 100;
    k.opaque("op", &sig(id)).unwrap();
    assert!(k.env.id() > id);
    assert!(k.opaque("bad", &sig(Id::MAX)).is_err());
    assert!(!k.env.globals.contains_key("bad"));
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
        reject_core(
            src,
            true,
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
    // Even an anonymous pattern retains a binder in the lowered tree.
    // A catch-all binds the whole scrutinee, not a strict subterm.
    reject_core(
        r"f : Nat -> Nat
f = \{ _ => 0; }",
        true,
        |core| {
            let Case(arms) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            let Lam(i, name, body) = &mut arms[0].1 else {
                panic!()
            };
            **body = call("f", [Local(*i, name.clone())]);
        },
        "does not decrease",
    );
    let src = r"D ::= Z | S D
f : D -> Nat
f = \{ Z => 0; S x => 1; }";
    reject_core(
        src,
        true,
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
fn refinement_and_forged_slots_cannot_turn_a_parameter_into_a_child() {
    // Under Nested, x : Tree Nat, so the recursive application is well
    // typed. But x is an ordinary parameter field, not a recursive child.
    let src = r"Tree a ::= Leaf | Step a (Tree a)
IsTree : Type -> Type
IsTree ::= { Nested : IsTree (Tree Nat); }
ignore : (IsTree Nat -> Nat) -> Nat
ignore = k => 0
g : {a : Type} -> Tree a -> IsTree a -> Nat
g = t => w => 0
f : {a : Type} -> Tree a -> IsTree a -> Nat
f = \{ Leaf => w => 0; Step x tail => \{ Nested => ignore (g x); }; }";
    reject_core(
        src,
        true,
        |core| {
            fn recur(t: &Term) -> Term {
                if t == &c("g") {
                    c("f")
                } else {
                    t.map_children(recur)
                }
            }
            core.defs.insert("f".into(), recur(&core.defs["f"]));
            core.constructors.get_mut("Step").unwrap()[1] = inductive::Slot::Child;
            core.recursive.insert("f".into(), 1);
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
        "invalid projection",
    );
    replace(
        "main = 1",
        call("drv", [Record(Fields::new())]),
        "unknown or malformed primitive",
    );
}

#[test]
fn record_policy_requires_actual_patch_evidence_before_overlay() {
    for (src, policy, label, ty) in [
        (
            "main = merge { a = 1 } { b = 2 }",
            "#row.merge",
            "a",
            c("Nat"),
        ),
        (
            "main = override { a = 1 } { a = 2 }",
            "#row.override",
            "b",
            c("Nat"),
        ),
        (
            "main = override { a = 1 } { a = 2 }",
            "#row.override",
            "a",
            c("Text"),
        ),
    ] {
        reject(
            src,
            |core| {
                let App(f, args) = core.defs.get_mut("main").unwrap() else {
                    panic!()
                };
                assert_eq!(**f, c(policy));
                args[1] = Row(Fields::from([(label.into(), ty)]));
            },
            "cannot establish evidence",
        );
        reject(
            src,
            |core| {
                let App(_, args) = core.defs.get_mut("main").unwrap() else {
                    panic!()
                };
                args[4] = Record(Fields::from([("other".into(), Nat(1u8.into()))]));
            },
            "record fields differ",
        );
    }
    for op in ["merge", "overlay", "override"] {
        replace(
            "main = {}",
            call(op, [Record(Fields::new()), Record(Fields::new())]),
            "unknown or malformed primitive",
        );
    }
}

#[test]
fn map_replay_checks_keys_element_types_and_the_entire_patch() {
    fn args<'a>(core: &'a mut Checker, op: &str) -> &'a mut [Term] {
        let Lam(_, _, body) = core.defs.get_mut("f").unwrap() else {
            panic!()
        };
        let App(head, args) = &mut **body else {
            panic!()
        };
        assert_eq!(**head, c(op));
        args
    }
    fn probe<'a>(core: &'a mut Checker, adapter: &str) -> &'a mut [Term] {
        let Some(App(head, inputs)) = args(core, adapter).last_mut() else {
            panic!()
        };
        assert_eq!(**head, c("#map.probe"));
        inputs
    }
    let get = r#"f : Packages ["cc"] -> Drv
f = p => p.cc"#;
    reject(
        get,
        |core| {
            args(core, "#map.get")[1] =
                call("Member", [Text("ld".into()), List(vec![Text("cc".into())])]);
            probe(core, "#map.get")[3] = Text("ld".into());
        },
        "cannot establish evidence",
    );
    // Keep the valid membership proof but attach it to a different probe.
    reject(
        get,
        |core| probe(core, "#map.get")[3] = Text("ld".into()),
        "Member",
    );
    reject(
        get,
        |core| {
            // The certificate still proves membership at slot zero, now for
            // a different manifest. The map operand must have that manifest.
            args(core, "#map.get")[1] =
                call("Member", [Text("ld".into()), List(vec![Text("ld".into())])]);
            let args = probe(core, "#map.get");
            args[1] = List(vec![Text("ld".into())]);
            args[3] = Text("ld".into());
        },
        "expected KnownMap",
    );
    reject(
        r#"f : Packages ["cc"] -> Option Drv
f = p => p["cc"]"#,
        |core| probe(core, "#map.lookup")[0] = c("Nat"),
        "expected KnownMap",
    );
    let replace = r#"f : Packages ["cc"] -> Packages ["cc"]
f = p => override p { cc = p.cc }"#;
    for (key, ty) in [("ld", c("Drv")), ("cc", c("Nat"))] {
        reject(
            replace,
            |core| {
                let args = args(core, "#map.replace");
                args[2] = Row(Fields::from([(key.into(), ty)]));
            },
            "cannot establish evidence",
        );
    }
    reject(
        replace,
        |core| {
            args(core, "#map.replace")[6] = Record(Fields::from([("cc".into(), Nat(1u8.into()))]));
        },
        "expected Drv",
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
            // Prime the elaborator cache explicitly, independent of hover collection.
            assert!(matches!(core.nf(&c("tools")), List(_)));
            assert!(core.text_lists.borrow().contains_key("tools"));
            core.defs
                .insert("tools".into(), List(vec![Text("ld".into())]));
            core.globals.get_mut("p").unwrap().ty = core.signatures["p"].clone();
        },
        "cannot establish evidence",
    );
}

// The same successful elaboration must stop replaying when a theorem it
// needs is unavailable, even though every list position is still correct.
fn requires_lemmas(src: &str, names: &[&str]) {
    let p = bundled(src).unwrap();
    let mut core = Checker::default();
    core.prelude();
    let prelude = core.prelude_context();
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    Kernel::compat(&prelude).recheck(&p, &core).unwrap();
    for &name in names {
        let mut kernel = Kernel::compat(&prelude);
        assert!(!kernel.env.defs.contains_key(name));
        kernel.env.globals.remove(name).unwrap();
        let d = kernel.recheck(&p, &core).expect_err(name);
        assert!(
            d.message.contains("cannot establish evidence"),
            "{name}: {d:?}"
        );
    }
}

#[test]
fn list_certificates_apply_the_sealed_introduction_and_projection_lemmas() {
    requires_lemmas(
        r#"needed : Requires ["ld", "cc"] ["cc", "as", "ld"]
needed = evidence
pick : (p : Nat -> Prop) -> All p [1, 2, 3] -> p 3
pick = p => all => evidence"#,
        &[
            "#list.here",
            "#list.there",
            "#list.empty",
            "#list.prepend",
            "#list.head",
            "#list.tail",
        ],
    );
}

#[test]
fn comparison_and_positivity_require_the_checked_order_lemmas() {
    requires_lemmas(
        r#"gt : 5 > 2
gt = evidence
lt : 2 < 5
lt = evidence
ge : (x : Nat) -> x >= 0
ge = x => evidence
le : (x : Nat) -> x <= x
le = x => evidence
left : (x : Nat) -> (y : Nat) -> (x > 0) -> x + y > 0
left = x => y => hx => evidence
right : (x : Nat) -> (y : Nat) -> (y > 0) -> x + y > 0
right = x => y => hy => evidence
both : (x : Nat) -> (y : Nat) -> (x > 0) -> (y > 0) -> Nat
both = x => y => hx => hy => 42 / (x * y)"#,
        &[
            "#order.greater",
            "#order.less",
            "#order.atLeast",
            "#order.atMost",
            "#order.addLeft",
            "#order.addRight",
            "#order.product",
        ],
    );
}

#[test]
fn weakening_requires_the_specific_library_proofs() {
    requires_lemmas(
        include_str!("../../../../tests/order.nk"),
        &["#order.weaken", "#order.weakenLess", "#order.equalAtLeast"],
    );
}

#[test]
fn introductions_come_from_sealed_signatures_not_the_search_index() {
    let mut env = Checker::default();
    env.prelude();
    let library = bundled(
        r"Tagged : Bool -> Prop
Tagged = b => b === b
tag : (b : Bool) -> Tagged b
tag = b => Refl",
    )
    .unwrap();
    env.seal(&library).unwrap();
    let program = bundled("p : Tagged True\np = evidence").unwrap();
    let kernel = Kernel::compat(&env);
    env.elaborate(&program);
    assert!(env.report.errors.is_empty(), "{:?}", env.report.errors);
    assert!(kernel.env.hints.introductions.is_empty());
    kernel.recheck(&program, &env).unwrap();
}

#[test]
fn erased_applications_require_previously_sealed_proofs() {
    // ListNil Nat has exactly the requested type but must produce data,
    // not an erased certificate. The active declaration is also off limits.
    for name in ["ListNil", "empty"] {
        reject(
            "empty : {a : Type} -> List a\nempty = []",
            |core| {
                // Only the replayed prelude can assign this authority.
                core.globals.get_mut(name).unwrap().role = Role::Theorem;
                let Lam(_, _, body) = core.defs.get_mut("empty").unwrap() else {
                    panic!()
                };
                **body = Certificate(1);
                core.certificates.insert(
                    1,
                    proof::Proof::Apply(
                        proof::Rule {
                            name: name.into(),
                            operand: None,
                        },
                        vec![],
                    ),
                );
            },
            "cannot establish evidence",
        );
    }
}

#[test]
fn order_replay_rejects_false_comparisons_and_mismatched_premises() {
    use proof::Proof::*;
    for (op, x, y) in [(">", 2u8, 2u8), ("<", 3, 2), (">=", 1, 2), ("<=", 1, 0)] {
        reject(
            "ok : 2 > 1\nok = evidence",
            |core| {
                let ty = call(op, [Term::Nat(x.into()), Term::Nat(y.into())]);
                core.signatures.insert("ok".into(), ty.clone());
                core.globals.get_mut("ok").unwrap().ty = ty;
            },
            "cannot establish evidence",
        );
    }
    let apply = |name: &str, operand, ps| {
        Apply(
            proof::Rule {
                name: name.into(),
                operand,
            },
            ps,
        )
    };
    for bad in [
        apply("#order.less", None, vec![Refl]),
        apply("#order.greater", Some(9), vec![Refl]),
        apply("#order.greater", None, vec![]),
        apply("#order.greater", None, vec![Refl, Refl]),
        apply("#order.addLeft", Some(0), vec![Refl]),
        evidence::member(0),
    ] {
        reject(
            "main = 12 / 3",
            |core| {
                *core.certificates.values_mut().next().unwrap() = bad;
            },
            "cannot establish evidence",
        );
    }
    reject(
        "both : (x : Nat) -> (y : Nat) -> (x > 0) -> (y > 0) -> Nat\nboth = x => y => hx => hy => 42 / (x * y)",
        |core| {
            *core.certificates.values_mut().next().unwrap() =
                apply("#order.product", Some(0), vec![Local(2), Local(2)]);
        },
        "cannot establish evidence",
    );
}

#[test]
fn list_replay_checks_each_theorem_domain_and_conclusion() {
    let mut env = Checker::default();
    env.prelude();
    let k = Text("cc".into());
    let goal = call("Member", [k.clone(), List(vec![k])]);
    let proof = evidence::member(0);
    assert!(Kernel::compat(&env).proves(&proof, &goal));
    let original = env.globals["#list.here"].ty.clone();
    for pos in [0, 1, 2] {
        let mut ty = original.clone();
        match pos {
            0 => *binder(&mut ty, 0).0 = c("Nat"),
            1 => *binder(&mut ty, 1).0 = call("List", [c("Nat")]),
            _ => *binder(&mut ty, 1).1 = call("Member", [Text("as".into()), List(vec![])]),
        }
        env.globals.get_mut("#list.here").unwrap().ty = ty;
        assert!(!Kernel::compat(&env).proves(&proof, &goal));
    }
}

#[test]
fn chains_work_with_unrelated_predicates_and_reject_corrupt_runs() {
    use proof::{Input::*, Proof, Run};
    let mut env = Checker::default();
    env.prelude();
    env.seal(
        &bundled(
            r"Marked : List Bool -> Prop
Marked = xs => xs === xs
start : Marked []
start = Refl
extendMark : (x : Bool) -> (xs : List Bool) -> Marked xs -> Marked (ListCons x xs)
extendMark = x => xs => h => Refl",
        )
        .unwrap(),
    )
    .unwrap();
    let goal = call("Marked", [List(vec![c("True"), c("False")])]);
    let runs = vec![
        Run {
            name: "start",
            inputs: &[],
            positions: 0..1,
            proofs: vec![],
        },
        Run {
            name: "extendMark",
            inputs: &[Head, Tail],
            positions: 0..2,
            proofs: vec![],
        },
    ];
    assert!(Kernel::compat(&env).proves(&Proof::Chain(None, runs.clone()), &goal));
    for change in 0..6 {
        let mut bad = runs.clone();
        match change {
            0 => bad[1].inputs = &[Tail, Head],
            1 => bad[1].inputs = &[Param(0), Tail],
            2 => bad[1].positions = 0..usize::MAX,
            3 => bad[1].positions = 0..3,
            4 => bad[1].proofs.push(Proof::Refl),
            _ => bad[0].name = "Marked",
        }
        assert!(!Kernel::compat(&env).proves(&Proof::Chain(None, bad), &goal));
    }
    // Ordinary explicit arguments are evidence only at a proposition.
    let program = bundled(
        "useMark : (xs : List Bool) -> Marked xs -> Marked xs\nuseMark = xs => h => evidence",
    )
    .unwrap();
    let kernel = Kernel::compat(&env);
    env.elaborate(&program);
    assert!(env.report.errors.is_empty(), "{:?}", env.report.errors);
    assert_eq!(env.certificates.values().next(), Some(&Proof::Local(1)));
    kernel.recheck(&program, &env).unwrap();
}

#[test]
fn explicit_data_arguments_cannot_be_local_evidence() {
    reject(
        "f : List Bool -> List Bool\nf = xs => xs",
        |core| {
            let Lam(_, _, body) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            **body = Certificate(1);
            core.certificates.insert(1, proof::Proof::Local(0));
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
    wrong(
        "p : 3 === 3\np = Refl",
        Proof::Apply(
            proof::Rule {
                name: "#order.atLeast".into(),
                operand: None,
            },
            vec![Proof::Refl],
        ),
        failure,
    );
    wrong("main = 8 / 2", Proof::Local(0), failure);
    wrong("main = divide 8 2", Proof::Refl, failure);
    wrong(
        r#"p : Member "cc" ["ld", "cc"]
p = evidence"#,
        evidence::member(0),
        failure,
    );
    wrong(
        r#"p : Requires ["cc", "ld"] ["cc", "ld"]
p = evidence"#,
        evidence::all(vec![evidence::member(0)]),
        failure,
    );
    wrong(
        r#"f : {ks : List Text} -> ?{Requires ["cc", "ld"] ks} -> Packages ks -> Drv
f = p => p.cc"#,
        evidence::element(1, 1),
        failure,
    );
    wrong(
        "f : (x : Nat) -> (y : Nat) -> (z : Nat) -> (x === y) -> (y === z) -> x === z\nf = x => y => z => xy => yz => evidence",
        Proof::Local(3),
        failure,
    );
}

#[test]
fn certificates_require_a_derivation_and_an_expected_proposition() {
    reject(
        "main = 8 / 2",
        |core| core.certificates.clear(),
        "cannot establish evidence",
    );
    replace(
        "main = 8 / 2",
        call("divide", [Nat(8u8.into()), Nat(2u8.into()), c("#proof")]),
        "cannot establish evidence",
    );
    replace("main = 1", Certificate(999), "cannot establish evidence");
    replace(
        "main = 1",
        Lam(1, "ignored".into(), Box::new(Nat(1u8.into()))).app(Certificate(999)),
        "proof needs an expected proposition",
    );
}

#[test]
fn quotient_requires_a_refutation_for_the_actual_divisor() {
    replace(
        "main = 8 / 2",
        call("/", [Nat(8u8.into()), Nat(2u8.into())]),
        "unknown or malformed primitive",
    );
    replace(
        "main = 8 / 2",
        call(
            "#nat.quotient",
            [
                Nat(8u8.into()),
                Nat(2u8.into()),
                c("#proof"),
                Nat(1u8.into()),
            ],
        ),
        "cannot establish evidence",
    );
    for n in [0u8, 4] {
        reject(
            "main = 8 / 2",
            |core| {
                let ("divide", [x, y, h]) = core.defs["main"].named() else {
                    panic!()
                };
                let nonzero = call("#order.nonzero", [y.clone(), h.clone()]);
                let forged = call(
                    "#nat.quotient",
                    [x.clone(), Nat(n.into()), nonzero, Nat(1u8.into())],
                );
                core.defs.insert("main".into(), forged);
            },
            "expected",
        );
    }
}

#[test]
fn equality_replay_never_reorients_or_reorders_submitted_proofs() {
    use proof::{Proof::*, Side::*};
    let src = "join : (x : Nat) -> (y : Nat) -> (z : Nat) -> (x === y) -> (z === y) -> x === z\njoin = x => y => z => xy => zy => evidence";
    for step in [
        Subst(Right, Box::new(Local(4)), Box::new(Local(3))),
        Subst(
            Right,
            Box::new(Local(3)),
            Box::new(Subst(Left, Box::new(Local(4)), Box::new(Refl))),
        ),
        Subst(Left, Box::new(Local(0)), Box::new(Refl)),
        Subst(Left, Box::new(Local(4)), Box::new(Local(3))),
    ] {
        reject(
            src,
            |core| {
                *core.certificates.values_mut().next().unwrap() = step;
            },
            "cannot establish evidence",
        );
    }
}

#[test]
fn substitution_requires_the_payload_at_the_witness_carrier() {
    // Both empty lists normalize to the same compact term. Replacing the
    // reflexive payload by a proof at List Bool must still fail.
    let src = r"ns : List Nat
ns = []
bs : List Bool
bs = []
f : (xs : List Nat) -> (ns === xs) -> (bs === bs) -> ns === xs
f = xs => eq => other => evidence";
    reject(
        src,
        |core| {
            use proof::{Proof::*, Side};
            *core.certificates.values_mut().next().unwrap() =
                Subst(Side::Right, Box::new(Local(1)), Box::new(Local(2)));
        },
        "cannot establish evidence",
    );
}

#[test]
fn equality_search_compiles_checked_bodies_but_replay_needs_no_templates() {
    let p = bundled(include_str!("../../../../tests/equality.nk")).unwrap();
    let mut core = Checker::default();
    core.prelude();
    let prelude = core.prelude_context();
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    let kernel = Kernel::compat(&prelude);
    assert!(kernel.env.hints.equality_steps.is_empty());
    kernel.recheck(&p, &core).unwrap();
    for (lemma, slot, bad) in [
        ("sym", 1, c("#y")),
        ("sym", 3, c("Type")),
        (
            "sym",
            4,
            Lam(
                1,
                "w".into(),
                Box::new(call("=", [c("#a"), c("#x"), c("#y")])),
            ),
        ),
        ("sym", 6, c("#p")),
        ("trans", 5, c("#p")),
        ("trans", 6, c("#proof")),
    ] {
        let mut search = prelude.prelude_context();
        let App(_, args) = search.hints.equality_steps.get_mut(lemma).unwrap() else {
            panic!()
        };
        args[slot] = bad;
        search.elaborate(&p);
        assert!(
            search
                .report
                .errors
                .iter()
                .any(|d| d.message.contains("cannot establish evidence")),
            "{lemma}: {:?}",
            search.report.errors
        );
    }
}

fn binder(ty: &mut Term, position: usize) -> (&mut Term, &mut Term) {
    let Pi(_, _, _, domain, rest) = ty else {
        panic!("expected binder")
    };
    if position == 0 {
        (domain, rest)
    } else {
        binder(rest, position - 1)
    }
}

// These are well-formed types in isolation. None is the type of the
// eliminator implemented by the corresponding reduction rule.
#[test]
fn generated_eliminators_must_realize_the_constructor_rules() {
    let tree = "Tree ::= Leaf Nat | Node Tree Tree";
    reject(
        tree,
        |core| {
            core.globals.get_mut("foldTree").unwrap().ty =
                call("=", [c("Nat"), Nat(0u8.into()), Nat(1u8.into())]);
        },
        "invalid eliminator `foldTree`",
    );
    reject(
        tree,
        |core| {
            let ty = core.globals["recTree"].ty.clone();
            core.globals.get_mut("inductTree").unwrap().ty = ty;
        },
        "invalid eliminator `inductTree`",
    );
    reject(
        tree,
        |core| {
            // A node has two children. The second hypothesis must concern
            // the right child even though both children have the same type.
            core.fresh.set(Id::MAX);
            let ty = &mut core.globals.get_mut("recTree").unwrap().ty;
            let (node, _) = binder(ty, 2);
            let (first, rest) = binder(node, 2);
            *binder(rest, 0).0 = first.clone();
        },
        "invalid eliminator `recTree`",
    );
}

#[test]
fn kernel_rejects_negative_and_nonuniform_constructor_types() {
    reject(
        "Tree ::= Leaf Nat",
        |core| {
            core.globals.get_mut("Leaf").unwrap().ty = arrow(arrow(c("Tree"), c("Nat")), c("Tree"));
        },
        "strictly positive",
    );
    reject(
        "Box a ::= Wrap a",
        |core| {
            let (_, result) = binder(&mut core.globals.get_mut("Wrap").unwrap().ty, 1);
            *result = call("Box", [c("Nat")]);
        },
        "uniform parameters",
    );
}

#[test]
fn indexed_handlers_must_use_the_actual_constructor_and_checked_index() {
    let src = "D : Nat -> Type\nD ::= { A : D 1; B : D 1; }";
    reject(
        src,
        |core| {
            let ty = &mut core.globals.get_mut("recD").unwrap().ty;
            let (a, rest) = binder(ty, 1);
            *binder(rest, 0).0 = a.clone();
        },
        "invalid eliminator `recD`",
    );
    reject(
        src,
        |core| {
            // Even an invalid ascription would disappear under normalization.
            let ty = &mut core.globals.get_mut("inductD").unwrap().ty;
            let (handler, _) = binder(ty, 1);
            *handler = handler.clone().annotated(c("Nat"));
        },
        "invalid eliminator `inductD`",
    );
}

#[test]
fn literal_bridge_rejects_an_incompatible_checked_family() {
    // These would all be valid ordinary inductive declarations. The host
    // representation also needs the right constructor order and field types.
    let src = include_str!("../data.nk");
    for changed in [
        src.replace("NatZero | NatSucc Nat", "NatSucc Nat | NatZero"),
        src.replace("ListCons a (List a)", "ListCons Nat (List a)"),
        src.replace("Some a", "Some Nat"),
    ] {
        let mut base = Checker::default();
        base.builtin = true;
        base.global("Type", c("#Kind"), None);
        base.global("Prop", c("Type"), None);
        let data = base.checked_library(&bundled(&changed).unwrap()).unwrap();
        assert!(data.check_host_layouts().is_err(), "{changed}");
    }
}

#[test]
fn pair_fields_and_projection_families_are_rechecked_as_applications() {
    let src = "z : Sigma Nat (n => n === 1)\nz = Pair 1 Refl\nmain = fst z";
    reject(
        src,
        |core| {
            let App(_, args) = core.defs.get_mut("z").unwrap() else {
                unreachable!()
            };
            args[2] = Nat(2u8.into());
        },
        "cannot establish evidence",
    );
    reject(
        src,
        |core| {
            let App(_, args) = core.defs.get_mut("main").unwrap() else {
                unreachable!()
            };
            let Lam(_, _, result) = &mut args[1] else {
                unreachable!()
            };
            **result = call("=", [c("Nat"), Nat(0u8.into()), Nat(0u8.into())]);
        },
        "expected Sigma",
    );
    // There is no privileged raw constructor or projection left in the kernel.
    replace(src, call("fst", [c("z")]), "unknown or malformed primitive");
    replace(
        src,
        call("Pair", [Nat(1u8.into()), c("#proof")]),
        "unknown or malformed primitive",
    );
}

#[test]
fn substitution_reconstructs_the_goal_before_it_can_reduce() {
    let original = [
        c("Nat"),
        Nat(1u8.into()),
        Nat(1u8.into()),
        c("Type"),
        Lam(1, "k".into(), Box::new(c("Nat"))),
        c("#proof"),
        Nat(7u8.into()),
    ];
    // Even though the family ignores the index and both endpoints reduce
    // to 1, the proof and the payload still have to check at their own types.
    for (slot, bad, msg) in [
        (0, c("Bool"), "expected Bool"),
        (1, c("True"), "expected Nat"),
        (2, Nat(2u8.into()), "cannot establish evidence"),
        (3, c("#Kind"), "invalid substitution sort"),
        (3, c("Prop"), "expected Prop"),
        (4, Lam(1, "k".into(), Box::new(c("Type"))), "expected Type"),
        (5, c("True"), "found Bool"),
        (6, c("False"), "expected Nat"),
    ] {
        let mut args = original.clone();
        args[slot] = bad;
        replace("main = 7", call("#subst", args), msg);
    }
}

#[test]
fn field_copy_uses_the_source_type_and_the_destination_label() {
    let mut prelude = Checker::default();
    prelude.prelude();
    let mut kernel = Kernel::compat(&prelude);
    let fields = |a, b| Fields::from([("old".into(), a), ("new".into(), b)]);
    let copy = |source: &str, target: &str| {
        call(
            "#row.copy",
            [
                Row(fields(c("Nat"), c("Bool"))),
                Text(source.into()),
                Text(target.into()),
                Record(fields(Nat(7u8.into()), c("True"))),
            ],
        )
    };
    for (source, ty, value) in [
        ("old", Some(c("Nat")), Some(Nat(7u8.into()))),
        ("new", Some(c("Bool")), Some(c("True"))),
        ("absent", None, None),
    ] {
        let output = |x: Option<Term>| x.into_iter().map(|v| ("new".into(), v)).collect();
        let term = copy(source, "new");
        let inferred = kernel.infer(&term).unwrap();
        assert_eq!(kernel.env.nf(&inferred), call("Record", [Row(output(ty))]));
        assert_eq!(kernel.env.nf(&term), Record(output(value)));
    }
    for (source, target) in [("new", "new"), ("absent", "new"), ("old", "other")] {
        replace("main = { new = 7 }", copy(source, target), "expected");
    }
}

#[test]
fn selecting_through_a_patch_keeps_both_labels_and_never_guesses_absence() {
    let mut env = Checker::default();
    env.prelude();
    let base = Local(env.id(), "s".into());
    let unknown = Local(env.id(), "key".into());
    let singleton = |key: &str| Row(Fields::from([(key.into(), c("Nat"))]));
    let patch = call("#row.union", [base.clone(), singleton("old")]);
    let select = |row, source| call("#row.select", [row, source, Text("new".into())]);
    assert_eq!(
        env.nf(&select(patch.clone(), Text("old".into()))),
        singleton("new")
    );
    let other = Text("other".into());
    assert_eq!(
        env.nf(&select(patch.clone(), other.clone())),
        select(base, other)
    );
    let stuck = select(patch, unknown);
    assert_eq!(env.nf(&stuck), stuck);
    let keys = call("#row.schemaKeys", [stuck]);
    assert_eq!(env.nf(&keys), keys);
}

#[test]
fn schema_replay_checks_the_observation_not_the_predicate_name() {
    let src = r#"main = insert "new" 2 { old = 1 }"#;
    for (slot, bad, error) in [
        (2, Text("old".into()), "cannot establish evidence"),
        (
            1,
            Row(Fields::from([("other".into(), c("Nat"))])),
            "cannot establish evidence",
        ),
        (
            1,
            Row(Fields::from([
                ("value".into(), c("Nat")),
                ("extra".into(), c("Nat")),
            ])),
            "cannot establish evidence",
        ),
        (
            5,
            Record(Fields::from([("value".into(), c("True"))])),
            "expected Nat",
        ),
    ] {
        reject(
            src,
            |core| {
                let App(f, args) = core.defs.get_mut("main").unwrap() else {
                    panic!()
                };
                assert_eq!(**f, c("#row.insert"));
                args[slot] = bad;
            },
            error,
        );
    }
    replace(
        "main = {}",
        call(
            "insert",
            [Text("x".into()), Nat(1u8.into()), Record(Fields::new())],
        ),
        "unknown or malformed primitive",
    );

    // Use the wrong local equation while preserving the original goal.
    reject(
        r#"get : {s : Schema} -> ?{HasField s "x" Nat} -> Record s -> Nat
get = r => r.x"#,
        |core| {
            let mut body = core.defs.get_mut("get").unwrap();
            while let Lam(_, _, rest) = body {
                body = rest;
            }
            let Proj(record, _) = body else { panic!() };
            let App(_, args) = &**record else { panic!() };
            **record = args[3].clone();
        },
        "invalid projection",
    );

    for (domain, key) in [("s", "x"), ("t", "y")] {
        let src = format!(
            r#"read : {{s : Schema}} -> {{t : Schema}} -> ?{{HasField {domain} "{key}" Nat}} -> ?{{HasField t "x" Nat}} -> Record t -> Nat
read = r => r.x"#
        );
        reject(
            &src,
            |core| {
                assert!(core.certificates.is_empty());
                let mut body = core.defs.get_mut("read").unwrap();
                let mut vars = vec![];
                while let Lam(id, name, rest) = body {
                    vars.push(Local(*id, name.clone()));
                    body = rest;
                }
                let Proj(record, _) = body else { panic!() };
                let App(head, args) = &mut **record else {
                    panic!()
                };
                assert_eq!(**head, c("#row.narrow"));
                assert_eq!(args[4], vars[3]);
                args[4] = vars[2].clone();
            },
            "expected HasField",
        );
    }
}

#[test]
fn only_checked_adapter_signatures_select_recipe_shapes() {
    let mut env = Checker::default();
    env.prelude();
    let extra = bundled("pass : (r : { original : Drv }) -> Drv\npass = r => r.original").unwrap();
    let use_it = bundled("f : Drv -> Drv\nf = d => package { original = d }").unwrap();
    let mut before = env.prelude_context();
    before.elaborate(&extra);
    assert!(
        before.report.errors.is_empty(),
        "{:?}",
        before.report.errors
    );
    before.elaborate(&use_it);
    assert!(!before.report.errors.is_empty());

    // Install the very same definition as a private adapter. Its input
    // shape is new; neither the elaborator nor replay knows its name.
    env.build_adapters(&extra).unwrap();
    let duplicate =
        bundled("other : (r : { original : Drv }) -> Drv\nother = r => r.original").unwrap();
    let err = env.build_adapters(&duplicate).unwrap_err();
    assert!(err.to_string().contains("duplicate build adapter shape"));
    assert!(!env.globals.contains_key("other"));
    let kernel = Kernel::compat(&env);
    assert!(kernel.env.hints.adapters.is_empty());
    env.elaborate(&use_it);
    assert!(env.report.errors.is_empty(), "{:?}", env.report.errors);
    assert!(env.defs["f"].references_global("pass"));
    kernel.recheck(&use_it, &env).unwrap();
}

#[test]
fn node_demands_policy_evidence_for_its_actual_schema() {
    let src = r#"main = drv { name = "base", system = "os", builder = "cmd", args = [], env = { OK = "ok" } }"#;
    // Try both the checked adapter and a direct host application with the
    // same certificates. Bypassing the adapter must not bypass the policy.
    let inputs = |core: &mut Checker, raw: bool| {
        let main = core.defs.get_mut("main").unwrap();
        let ("#nix.environment", [s, text, keys, Record(r)]) = main.named() else {
            panic!()
        };
        if raw {
            *main = call(
                "#nix.node",
                [
                    s.clone(),
                    text.clone(),
                    keys.clone(),
                    r["name"].clone(),
                    r["system"].clone(),
                    r["builder"].clone(),
                    r["args"].clone(),
                    r["env"].clone(),
                    c("None").app(c("Text")),
                ],
            );
        }
    };
    for raw in [false, true] {
        for (key, ty) in [
            ("out", c("Text")),
            ("__private", c("Text")),
            ("OK", c("Nat")),
        ] {
            reject(
                src,
                |core| {
                    inputs(core, raw);
                    let App(_, xs) = core.defs.get_mut("main").unwrap() else {
                        panic!()
                    };
                    xs[0] = Row(Fields::from([(key.into(), ty)]));
                },
                "cannot establish evidence",
            );
        }
        reject(
            src,
            |core| {
                inputs(core, raw);
                let App(_, xs) = core.defs.get_mut("main").unwrap() else {
                    panic!()
                };
                let wrong = Record(Fields::from([("out".into(), Text("wrong".into()))]));
                if raw {
                    xs[7] = wrong;
                } else {
                    let Record(r) = &mut xs[3] else { panic!() };
                    r.insert("env".into(), wrong);
                }
            },
            "record fields differ",
        );
    }
}

#[test]
fn replay_checks_the_size_of_hidden_existentials_before_elimination() {
    let src = r"Box ::= { Pack : {a : Type} -> a -> Box; }
get : Box -> Nat
get = \{ Pack _ => 0; }";
    reject_core(
        src,
        true,
        |core| {
            let ty = arrow(c("Box"), c("Type"));
            core.signatures.insert("get".into(), ty.clone());
            core.globals.get_mut("get").unwrap().ty = ty;
            let Case(arms) = core.defs.get_mut("get").unwrap() else {
                panic!()
            };
            let Lam(i, name, rest) = &mut arms[0].1 else {
                panic!()
            };
            let Lam(_, _, body) = &mut **rest else {
                panic!()
            };
            **body = Local(*i, name.clone());
        },
        "binds a large field",
    );
}

#[test]
fn nested_coverage_rechecks_the_executable_slots() {
    let src = include_str!("../../../../tests/coverage.nk");
    for (position, error) in [
        (1, "incorrect pattern layout"),
        (3, "incorrect pattern layout"),
        (5, "non-exhaustive"),
    ] {
        reject_core(
            src,
            true,
            |core| {
                let Case(arms) = core.defs.get_mut("pick").unwrap() else {
                    panic!()
                };
                let fields = &mut arms.last_mut().unwrap().0.args;
                assert_eq!(fields[1].name, "#index");
                assert_eq!(fields[3].name, "_");
                match position {
                    1 => fields[1].name = "_".into(),
                    3 => fields[3].name = "#index".into(),
                    // Duplicate the previous nested alternative without changing
                    // the number of arms or any binding in the branch body.
                    _ => fields[5].args[1].name = "False".into(),
                }
            },
            error,
        );
    }
}

#[test]
fn partial_index_solutions_cannot_remove_a_coverage_obligation() {
    let src = r"Tag : Nat -> Nat -> Type
Tag ::= {
  Known : {n : Nat} -> Tag n n;
  Other : {m : Nat} -> {k : Nat} -> (k === 1) -> Tag m (k - 1);
}
pick : Tag 0 0 -> Nat
pick = \{ Known => 0; _ => 1; }
one : 1 === 1
one = Refl
main = pick (Other one)";
    reject_core(
        src,
        true,
        |core| {
            // The first index solves m, but k - 1 = 0 is not invertible.
            // Other is inhabited, so replay still needs the fallback.
            let ty = call("Tag", [Nat(0u8.into()), Nat(0u8.into())]);
            let view = core.view("Other", &ty).unwrap();
            assert!(!view.compatible);
            assert!(matches!(view.fields[0].0, indices::Argument::Bind(_)));
            let Case(arms) = core.defs.get_mut("pick").unwrap() else {
                panic!()
            };
            arms.pop();
        },
        "non-exhaustive",
    );
}

#[test]
fn replay_checks_forced_and_existential_indices_without_elaborator_solutions() {
    let src = r"D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1); }
f : (n : Nat) -> D n -> Nat
f = n => \{ Z => 0; S x => 1; }
g : D 1 -> Nat
g = \{ S x => 2; }";
    // S binds a fresh hidden predecessor in f, but it is forced to 0 in g.
    for (name, marker) in [("f", "_"), ("g", "#index")] {
        reject_core(
            src,
            true,
            |core| {
                core.solutions.clear();
                let body = core.defs.get_mut(name).unwrap();
                let case = if let Lam(_, _, body) = body {
                    &mut **body
                } else {
                    body
                };
                let Case(arms) = case else { unreachable!() };
                arms.last_mut().unwrap().0.args[0].name = marker.into();
            },
            "incorrect pattern layout",
        );
    }
    reject_core(
        src,
        true,
        |core| {
            let Case(arms) = core.defs.get_mut("g").unwrap() else {
                unreachable!()
            };
            arms[0].0.name = "Z".into();
            arms[0].0.args.clear();
        },
        "incompatible pattern indices",
    );
}

#[test]
fn streaming_replay_agrees_for_directed_equality_trees() {
    use proof::{Proof, Side};
    let mut env = Checker::default();
    env.prelude();
    let mut k = Kernel::compat(&env);
    let carrier = arrow(c("Type"), c("Type"));
    let (_, x) = k.bind("x", &carrier, false);
    let (_, y) = k.bind("y", &carrier, false);
    let eq = |x: &Term, y: &Term| call("=", [carrier.clone(), x.clone(), y.clone()]);
    k.bind("xy", &eq(&x, &y), true);
    k.bind("yx", &eq(&y, &x), true);
    let leaves = [
        Proof::Refl,
        Proof::Local(0),
        Proof::Local(2),
        Proof::Local(3),
        Proof::Local(4),
    ];
    let mut accepted = 0;
    for side in [Side::Left, Side::Right] {
        for witness in &leaves {
            for payload in &leaves {
                let p = Proof::Subst(side, Box::new(witness.clone()), Box::new(payload.clone()));
                for goal in [eq(&x, &x), eq(&x, &y), eq(&y, &x), eq(&y, &y)] {
                    accepted += usize::from(k.proves(&p, &goal));
                }
            }
        }
    }
    assert_eq!(accepted, 8);
}

#[test]
fn folds_are_checked_constant_motive_adapters() {
    let mut base = Checker::default();
    base.prelude();
    let src = r"Tree a ::= Leaf a | Fork (Tree a) Nat (Tree a)
D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1); }
count : {n : Nat} -> D n -> Nat
count = foldD 0 (k => NatSucc k)
result : count (S (S Z)) === 2
result = Refl";
    let env = base.checked_library(&bundled(src).unwrap()).unwrap();
    for (fold, rec) in [
        ("iterNat", "recNat"),
        ("iterList", "recList"),
        ("foldTree", "recTree"),
        ("foldD", "recD"),
    ] {
        assert!(env.defs[fold].closed());
        assert!(env.defs[fold].references_global(rec));
        assert!(!env.defs[fold].references_global(fold));
    }
    // Use an asymmetric result to distinguish swapped children or payloads.
    let n = |v: u8| Nat(v.into());
    let leaf = |v| call("Leaf", [c("Nat"), n(v)]);
    let tree = call("Fork", [c("Nat"), leaf(9), n(3), leaf(2)]);
    let whole = call("foldTree", [c("Nat"), c("Nat"), c("leaf"), c("fork"), tree]);
    let expected = call("fork", [call("leaf", [n(9)]), n(3), call("leaf", [n(2)])]);
    assert_eq!(env.nf(&whole), expected);
}

#[test]
fn fold_adapter_reuses_formation_of_stuck_dependent_fields() {
    let src = r"T : Bool -> Type
T = \{ True => Nat; False => Bool; }
D ::= { Mk : (b : Bool) -> T b -> D; }
f : D -> Nat
f = foldD (b => x => 4)
main = f (Mk True 7)";
    let mut base = Checker::default();
    base.prelude();
    let env = base.checked_library(&bundled(src).unwrap()).unwrap();
    assert_eq!(env.nf(&c("main")), Nat(4u8.into()));
}

#[test]
fn translated_handlers_are_checked_without_a_self_binding() {
    let src = r"len : List Nat -> Nat
len = \{ ListNil => 0; ListCons x xs => NatSucc (len xs); }";
    reject(
        src,
        |core| {
            let App(head, args) = core.defs.get_mut("len").unwrap() else {
                panic!()
            };
            assert_eq!(**head, c("recList"));
            args[2] = c("True");
        },
        "expected Nat",
    );
    reject(
        src,
        |core| {
            let App(_, args) = core.defs.get_mut("len").unwrap() else {
                panic!()
            };
            args[2] = c("len").app(List(vec![]));
        },
        "recursion requires a matching lambda",
    );
}

#[test]
fn residual_recursion_cannot_escape_its_branch_guard() {
    // The first arm has no fields at all. In particular its second match
    // must not reopen the guard, even though the local depth is still zero.
    let src = r"g : Nat -> Nat -> Nat
g = x => y => x
f : Nat -> Nat -> Nat
f = \{ NatZero => \{ NatZero => 0; NatSucc k => g k 0; }; NatSucc x => n => f x n; }";
    reject_core(
        src,
        true,
        |core| {
            let Case(arms) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            let Case(second) = &mut arms[0].1 else {
                panic!()
            };
            let Lam(_, _, body) = &mut second[1].1 else {
                panic!()
            };
            let App(head, _) = &mut **body else { panic!() };
            **head = c("f");
            core.recursive.insert("f".into(), 1);
        },
        "does not decrease",
    );

    let src = r"ignore : (Nat -> Nat) -> Nat
ignore = h => 1
f : Nat -> Nat
f = \{ NatZero => 0; NatSucc x => f x; }";
    reject_core(
        src,
        true,
        |core| {
            let Case(arms) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            let Lam(_, _, body) = &mut arms[1].1 else {
                panic!()
            };
            **body = c("ignore").app(c("f"));
        },
        "unknown constant `f`",
    );
}

#[test]
fn history_slots_are_ordinary_checked_projections() {
    reject(
        include_str!("../../../../tests/descent.nk"),
        |core| {
            let route = &core.defs["route"];
            assert!(!route.any(&|x| matches!(x, Case(_))));
            fn corrupt(t: &Term) -> Term {
                if let Proj(record, _) = t
                    && matches!(**record, Local(..))
                {
                    return Proj(record.clone(), "absent".into());
                }
                t.map_children(corrupt)
            }
            core.defs.insert("route".into(), corrupt(route));
        },
        "missing field",
    );
}

#[test]
fn successor_handlers_cannot_assume_the_refined_index() {
    let src = r"D : Nat -> Type
D ::= { Z : D 0; S : {n : Nat} -> D n -> D (n + 1); }
prev : {n : Nat} -> D (n + 1) -> D n
prev = \{ S x => x; }";
    // Neither equality is reflexive inside the recursor's handler, even
    // though the extra argument supplied at the call site is reflexivity.
    for name in ["#index.absurd", "#index.cancel"] {
        reject(
            src,
            |core| {
                let body = &core.defs["prev"];
                assert!(!body.any(&|x| matches!(x, Case(_))));
                assert!(body.references_global(name));
                fn corrupt(t: &Term, name: &str) -> Term {
                    if t.named().0 == name {
                        if name == "#index.cancel" {
                            return c("#proof");
                        }
                        let [n, _, ty] = t.named().1 else { panic!() };
                        return call(name, [n.clone(), c("#proof"), ty.clone()]);
                    }
                    t.map_children(|x| corrupt(x, name))
                }
                core.defs.insert("prev".into(), corrupt(body, name));
            },
            "cannot establish evidence",
        );
    }
}

#[test]
fn dependent_history_rejects_the_wrong_existing_projection() {
    reject(
        include_str!("../../../../tests/dependent-descent.nk"),
        |core| {
            for name in ["make", "copy", "withProof"] {
                let body = &core.defs[name];
                assert!(!body.any(&|x| matches!(x, Case(_))));
                assert!(!body.references_global(name));
                assert!(!core.recursive.contains_key(name));
            }
            fn corrupt(t: &Term) -> Term {
                if let Proj(record, key) = t
                    && key == "#result[0]"
                {
                    // A real slot, but for the child rather than the grandchild.
                    return Proj(record.clone(), "#result[]".into());
                }
                t.map_children(corrupt)
            }
            core.defs.insert("make".into(), corrupt(&core.defs["make"]));
        },
        "expected D",
    );
}

#[test]
fn proof_history_cannot_read_the_child_instead_of_the_grandchild() {
    reject(
        include_str!("../../../../tests/proof-descent.nk"),
        |core| {
            fn corrupt(t: &Term) -> Term {
                if let Proj(record, key) = t
                    && key == "#result[0]"
                {
                    return Proj(record.clone(), "#result[]".into());
                }
                t.map_children(corrupt)
            }
            let body = &core.defs["lengthProof"];
            assert!(body.references_global("inductD"));
            assert!(!body.any(&|t| matches!(t, Case(_))));
            core.defs.insert("lengthProof".into(), corrupt(body));
        },
        "expected",
    );
}

#[test]
fn replay_rejects_a_wrong_offset_in_an_otherwise_valid_transport() {
    reject(
        include_str!("../../../../tests/offsets.nk"),
        |core| {
            fn corrupt(t: &Term) -> Term {
                if let ("#index.cancelOffset", [_, m, n, eq]) = t.named() {
                    return call(
                        "#index.cancelOffset",
                        [Nat(1u8.into()), m.clone(), n.clone(), eq.clone()],
                    );
                }
                t.map_children(corrupt)
            }
            let body = &core.defs["back"];
            assert!(body.references_global("#index.cancelOffset"));
            core.defs.insert("back".into(), corrupt(body));
        },
        "expected",
    );
}

#[test]
fn reduced_replay_checks_nested_index_witnesses_without_the_source_refinements() {
    reject_reduced(
        include_str!("../../../../tests/coverage.nk"),
        |core| {
            let body = &core.defs["pick"];
            assert!(body.references_global("#index.cancel"));
            assert!(body.references_global("#index.absurd"));
            assert!(!body.any(&|t| matches!(t, Case(_) | Certificate(_))));
            // The inner D m handler needs m === 0, not just m + 1 === 1.
            fn corrupt(t: &Term) -> Term {
                if t.named().0 == "#index.cancel" {
                    return c("#proof");
                }
                t.map_children(corrupt)
            }
            core.defs.insert("pick".into(), corrupt(body));
        },
        "cannot establish evidence",
    );
}

#[test]
fn reduced_replay_does_not_read_even_a_valid_reflexivity_slot() {
    let p = bundled("p : 1 === 1\np = Refl\nmain = 1").unwrap();
    let mut base = Checker::default();
    base.prelude();
    let mut core = base.prelude_context();
    core.elaborate(&p);
    assert!(matches!(core.defs["p"], Certificate(_)));
    Kernel::compat(&base).recheck(&p, &core).unwrap();
    let error = Kernel::new(&base).recheck(&p, &core).unwrap_err();
    assert!(error.message.contains("compressed evidence"));
    core.defs.insert("p".into(), c("#proof"));
    core.certificates.clear();
    Kernel::new(&base).recheck(&p, &core).unwrap();
}

// Run the normal lowering pipeline first. The kernel must reject the edited
// term without consulting the original proof search or source patterns.
fn reject_reduced(src: &str, edit: impl FnOnce(&mut Checker), reason: &str) {
    let p = bundled(src).unwrap();
    let mut base = Checker::default();
    base.prelude();
    let mut core = base.prelude_context();
    core.expand_evidence = true;
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    Kernel::new(&base).recheck(&p, &core).unwrap();
    assert!(core.certificates.is_empty());
    edit(&mut core);
    let error = Kernel::new(&base).recheck(&p, &core).unwrap_err();
    assert!(error.message.contains(reason), "{error:?}");
}

#[test]
fn type_elimination_rechecks_eligibility_and_fixed_result() {
    reject_reduced(
        "Box ::= { Pack : Type -> Box; }",
        |core| {
            assert!(!core.recursors.contains_key("#family.Box"));
            core.global(
                "#family.Box",
                arrow(arrow(c("Type"), c("Type")), arrow(c("Box"), c("Type"))),
                None,
            );
        },
        "unsafe type elimination",
    );
    reject_reduced(
        "Tree ::= Leaf | Node Tree",
        |core| {
            let ty = &mut core.globals.get_mut("#family.Tree").unwrap().ty;
            // The recursive result is a small type, not an arbitrary value.
            let (node, _) = binder(ty, 1);
            *binder(node, 1).0 = c("Nat");
        },
        "invalid eliminator",
    );
}

#[test]
fn reduced_replay_rejects_a_changed_manifest_prefix() {
    let src = format!(
        "p : Member \"k\" [{}\"k\"]\np = evidence",
        "\"z\", ".repeat(71)
    );
    reject_reduced(
        &src,
        |core| {
            let App(head, args) = core.defs.get_mut("p").unwrap() else {
                panic!()
            };
            assert_eq!(**head, c("#list.weaken"));
            let List(chunk) = &mut args[2] else { panic!() };
            chunk[0] = Text("different".into());
        },
        "expected Member",
    );
}

#[test]
fn dependent_laws_do_not_authorize_reflexivity_in_replay() {
    reject_reduced(
        r"D : Nat -> Type
D ::= { Z : D 0; }
f : (n : Nat) -> D (n - n)
f = n => Z",
        |core| {
            let Lam(_, _, body) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            let App(head, args) = body.as_mut() else {
                panic!()
            };
            assert_eq!(**head, c("transport"));
            args[4] = c("#proof");
        },
        "cannot establish evidence",
    );
}
