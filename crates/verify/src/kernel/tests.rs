//! Mutate a successful elaboration, leaving the source untouched. A pass that
//! reparses the source or trusts the original inferred judgments would pass it.
use super::*;

fn reject(src: &str, change: impl FnOnce(&mut Checker), message: &str) {
    reject_program(bundled(src).unwrap(), change, message);
}

fn reject_program(p: Program, change: impl FnOnce(&mut Checker), message: &str) {
    let mut base = Checker::default();
    base.prelude();
    let mut core = base.prelude_context();
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    base.kernel().recheck(&core.submission(&p)).unwrap();
    assert!(core.proof_terms.is_empty());
    change(&mut core);
    let d = base
        .kernel()
        .recheck(&core.submission(&p))
        .expect_err("mutation passed replay");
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
    let src = "ignore : @{a : Type} -> a -> Nat\nignore = x => 0\nmain = ignore 1";
    replace(
        src,
        call("ignore", [c("Bool"), Nat(1u8.into())]),
        "expected Bool",
    );
    replace(src, call("ignore", [c("Type"), c("Nat")]), "found #Kind");
    replace(src, call("ignore", [c("Nat")]), "expected Nat");
}

// Small literal products are chains of cells. Mutate the actual field
// value without changing the type or the indices under test.
fn product_field<'a>(spec: &'a mut Term, key: &str) -> &'a mut Term {
    let App(wrap, args) = spec else { panic!() };
    assert_eq!(**wrap, c("#product.Wrap"));
    let mut cells = &mut args[2];
    loop {
        let App(cons, args) = cells else {
            panic!("missing {key}")
        };
        assert_eq!(**cons, c("#product.Cons"));
        let [Text(k), _, _, value, rest] = args.as_mut_slice() else {
            panic!()
        };
        if k == key {
            return value;
        }
        cells = rest;
    }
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
    reject(
        src,
        |core| {
            let App(_, choose) = core.defs.get_mut("main").unwrap() else {
                panic!()
            };
            let App(_, take) = &mut choose[1] else {
                panic!()
            };
            *product_field(&mut take[1], "values") = List(vec![c("True")]);
        },
        "expected Nat",
    );
}

#[test]
fn independent_replay_keeps_the_product_fields_in_operand_order() {
    let mut env = Checker::default();
    env.prelude();
    let mut kernel = env.kernel();
    let build = |ty| call("Build", [ty]);
    let (_, x) = kernel.bind("x", &build(c("Nat")));
    let (_, y) = kernel.bind("y", &build(c("Bool")));
    let pair = call("independent", [c("Nat"), c("Bool"), x, y]);
    let fields = |a, b| Fields::from([("first".into(), a), ("second".into(), b)]);
    let expected = fields(c("Nat"), c("Bool"));
    let product = build(env.product_type(expected.clone()));
    let swapped = build(env.product_type(fields(c("Bool"), c("Nat"))));
    let legacy = build(call("Record", [Row(expected)]));
    kernel.check(&pair, &product).unwrap();
    assert!(kernel.check(&pair, &swapped).is_err());
    assert!(kernel.check(&pair, &legacy).is_err());
    assert_eq!(kernel.environment().nf(&pair), pair);
}

#[test]
fn machine_replay_requires_products_at_both_levels() {
    let mut env = Checker::default();
    env.prelude();
    let layout = |product, fields| {
        if product {
            env.product_type(fields)
        } else {
            call("Record", [Row(fields)])
        }
    };
    // Identical labels and field types do not make either former schema
    // representation interchangeable with the product in the host domain.
    for (routine, token) in [(true, true), (true, false), (false, true), (false, false)] {
        let op = layout(
            token,
            Fields::from([
                ("op".into(), c("Text")),
                ("name".into(), c("Text")),
                ("value".into(), c("Nat")),
            ]),
        );
        let function = layout(
            routine,
            Fields::from([
                ("name".into(), c("Text")),
                ("params".into(), call("List", [c("Text")])),
                ("body".into(), call("List", [op])),
            ]),
        );
        let mut kernel = env.kernel();
        let domain = call("List", [function]);
        kernel.classifier(&domain).unwrap();
        let (_, code) = kernel.bind("code", &domain);
        let image = call("linuxX86_64", [Nat(0u8.into()), code]);
        assert_eq!(
            kernel.check(&image, &c("NativeImage")).is_ok(),
            routine && token
        );
        assert_eq!(kernel.environment().nf(&image), image);
    }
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
            [c("Nat"), c("#cmp.text"), List(vec![]), List(vec![])],
        ),
        "expected Nat",
    );
    replace(
        "main = True",
        call(
            naktam_core::compact::SAME_LENGTH,
            [c("Nat"), List(vec![]), List(vec![c("True")])],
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
fn text_comparison_uses_the_checked_body_and_plain_prefix_observation() {
    let mut env = Checker::default();
    env.prelude();
    let different = call("#cmp.text", [Text("a".into()), Text("ab".into())]);
    assert!(env.defs["#cmp.text"].references_global("#cmp.hasPrefix"));
    assert_eq!(env.nf(&different), c("False"));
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
fn length_specialization_preserves_open_spines_and_partial_applications() {
    use naktam_core::compact::{CONS, SAME_LENGTH};
    let mut env = Checker::default();
    env.prelude();
    let mut ordinary = env.kernel().into_environment();
    ordinary.list_operations.clear();
    let xs = Local(env.id(), "xs".into());
    let ys = Local(env.id(), "ys".into());
    let cons = |tail| call(CONS, [c("Bool"), c("True"), tail]);
    let length = |xs, ys| call(SAME_LENGTH, [c("Bool"), xs, ys]);
    let open = length(xs.clone(), ys.clone());
    assert!(env.defeq(&length(cons(xs.clone()), cons(ys.clone())), &open));
    assert!(env.defeq(&open, &ordinary.nf(&open)));
    assert!(!env.defeq(&open, &c("True")) && !env.defeq(&open, &c("False")));
    let partial = env.nf(&call(SAME_LENGTH, [c("Bool"), List(vec![])]));
    assert_eq!(env.nf(&partial.clone().app(List(vec![]))), c("True"));
    assert_eq!(env.nf(&partial.app(cons(ys))), c("False"));
}

#[test]
fn compact_comparison_propagates_stuck_elements() {
    use naktam_core::compact::LIST_COMPARE;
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
    let original = bundled("f : Nat\nf = 1\nD ::= { C : D; }").unwrap();
    let mut core = Checker::default();
    core.prelude();
    let prelude = core.prelude_context();
    core.elaborate(&original);
    prelude
        .kernel()
        .recheck(&core.submission(&original))
        .unwrap();
    for (indices, error) in [
        (&[0, 0, 1][..], "duplicate or late signature"),
        (&[1, 0], "duplicate or late signature"),
        (&[0], "missing definition"),
        (&[0, 1, 1], "duplicate definition"),
        (&[2, 2], "duplicate definition"),
    ] {
        let mut p = original.clone();
        p.items = indices.iter().map(|&i| original.items[i].clone()).collect();
        let d = prelude.kernel().recheck(&core.submission(&p)).unwrap_err();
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
        "#input:0",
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
        let d = prelude
            .kernel()
            .recheck(&core.submission(&p))
            .expect_err(name);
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
    let program = bundled("op : (x : Nat) -> x === x\nop = x => Refl").unwrap();
    let mut core = prelude.propose_library(&program).unwrap();
    let id = prelude.fresh.get() + 100;
    for i in [id, Id::MAX] {
        let x = Local(i, "x".into());
        let ty = Pi(
            Mode::Explicit,
            i,
            "x".into(),
            Box::new(c("Nat")),
            Box::new(call("=", [c("Nat"), x.clone(), x])),
        );
        core.signatures.insert("op".into(), ty.clone());
        core.globals.get_mut("op").unwrap().ty = ty;
        let result = prelude.kernel().recheck_sealed(&core.submission(&program));
        if i == id {
            assert!(result.unwrap().fresh > i);
        } else {
            assert!(result.is_err());
        }
    }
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
fn residual_matches_and_recursion_are_rejected_even_in_signed_definitions() {
    let src = "f : Nat -> Nat\nf = x => x";
    reject(
        src,
        |core| {
            core.defs.insert("f".into(), Case((), vec![]));
        },
        "residual pattern",
    );
    for body in [
        c("f"),
        Lam(1, "x".into(), Box::new(c("f").app(Local(1, "x".into())))),
    ] {
        reject(
            src,
            |core| {
                core.defs.insert("f".into(), body);
            },
            "residual recursion",
        );
    }
}

#[test]
fn forged_slots_cannot_authorize_a_recursive_call() {
    // At this instantiation the payload itself has tree type, but only the
    // final field is a recursive child. Stale frontend metadata is ignored.
    let src = r"Tree ::= a => { Leaf : Tree a; Step : a -> Tree a -> Tree a; }
g : Tree (Tree Nat) -> Nat
g = t => 0
f : Tree (Tree Nat) -> Nat
f = \{ Leaf => 0; Step x tail => g tail; }";
    reject(
        src,
        |core| {
            fn recur(t: &Term) -> Term {
                if t == &c("g") {
                    c("f")
                } else {
                    t.map_children(recur)
                }
            }
            let changed = recur(&core.defs["f"]);
            core.defs.insert("f".into(), changed);
            core.constructors.get_mut("Step").unwrap()[1] = inductive::Slot::Child;
        },
        "residual recursion",
    );
}

#[test]
fn entry_uses_the_actual_input_set_and_package_evidence() {
    reject(
        "main = pkgs => 1",
        |core| core.entry = Some(call("main", [c("#objects")])),
        "expected Objects",
    );
    reject(
        "main : Objects -> Build Objects\nmain = pure",
        |core| core.entry = Some(call("main", [c("#inputs")])),
        "found Objects",
    );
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

// Use the same private schema operations as the map and environment policies.
fn schema_case(src: &str) -> Program {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut names = BTreeMap::new();
    for source in [include_str!("../rows.nk"), include_str!("../schema.nk")] {
        names.extend(declarations(
            &naktam_syntax::parse(source).unwrap(),
            Some("#row"),
        ));
    }
    let mut file = naktam_syntax::parse(src).unwrap();
    Resolver::new(0, names, BTreeMap::new())
        .items(&mut file)
        .unwrap();
    naktam_elab::elaborate(&file, vec![]).unwrap()
}

#[test]
fn schema_keys_must_match_the_entire_patch_in_order() {
    let src = r#"observe : @{s : Schema} -> Record s -> (ks : List Text) -> ?{ks === schemaKeys s} -> List Text
observe = patch => ks => ks
main = observe { a = 3, b = 4 } ["a", "b"]"#;
    for keys in [
        vec!["a"],
        vec!["b", "a"],
        vec!["a", "b", "b"],
        vec!["a", "c"],
    ] {
        reject_program(
            schema_case(src),
            |core| {
                let App(_, args) = core.defs.get_mut("main").unwrap() else {
                    panic!()
                };
                args[2] = List(keys.into_iter().map(|k| Text(k.into())).collect());
            },
            "cannot establish evidence",
        );
    }
}

#[test]
fn removed_record_operations_are_neither_admitted_nor_reduced() {
    // Even a well-shaped call with the old IIEEEE telescope must stay
    // neutral in conversion and fail replay, not copy the patch binding.
    let transfer = call(
        "#row.transfer",
        [
            Row(Fields::new()),
            Row(Fields::from([("old".into(), c("Nat"))])),
            List(vec![Text("old".into())]),
            List(vec![Text("new".into())]),
            Record(Fields::new()),
            Record(Fields::from([("old".into(), Nat(7u8.into()))])),
        ],
    );
    let mut env = Checker::default();
    env.prelude();
    assert!(!env.host_layouts.contains_key("#row.transfer"));
    let mut kernel = env.kernel();
    let err = kernel.host("#row.transfer", &c("Type")).unwrap_err();
    assert!(err.to_string().contains("unclassified primitive"));
    assert_eq!(kernel.environment().nf(&transfer), transfer);
    replace(
        "main = { new = 7 }",
        transfer,
        "unknown or malformed primitive",
    );
    for op in ["merge", "overlay", "override"] {
        replace(
            "main = {}",
            call(op, [Record(Fields::new()), Record(Fields::new())]),
            "unknown or malformed primitive",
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
}

// A well-typed singleton with an independently chosen label index. The
// trusted host signature must check the payload, not just that index.
fn forged_row(index: &str, key: &str, ty: Term, value: Term) -> Term {
    let fields = [Text(key.into()), ty, c("#product.End")];
    let payload = call("#product.Cell", fields.clone());
    let cell = call(
        "#product.Cons",
        fields.into_iter().chain([value, c("#product.Nil")]),
    );
    call(
        "#product.Wrap",
        [List(vec![Text(index.into())]), payload, cell],
    )
}

#[test]
fn map_replay_checks_keys_element_types_and_the_entire_patch() {
    fn read(core: &mut Checker) -> (&mut Term, &mut Vec<Term>) {
        let Lam(_, _, body) = core.defs.get_mut("f").unwrap() else {
            panic!()
        };
        let App(head, args) = &mut **body else {
            panic!()
        };
        (&mut **head, args)
    }
    fn probe(core: &mut Checker) -> &mut [Term] {
        let (Ann(body, _), _) = read(core) else {
            panic!()
        };
        let mut t = &mut **body;
        while let Lam(_, _, next) = t {
            t = next;
        }
        let App(head, inputs) = t else { panic!() };
        assert_eq!(**head, c("#map.probe"));
        inputs
    }
    let get = r#"f : Packages ["cc"] -> Drv
f = p => p.cc"#;
    // Keep the valid membership proof but change the key at the call,
    // and independently alter the checked template's own probe.
    reject(get, |core| read(core).1[2] = Text("ld".into()), "expected");
    reject(get, |core| probe(core)[3] = Text("ld".into()), "expected");
    reject(
        get,
        |core| probe(core)[1] = List(vec![Text("ld".into())]),
        "expected KnownMap",
    );
    reject(
        get,
        |core| {
            // A correctly specialized template and proof for a forged manifest
            // cannot accept a map with a different manifest.
            let keys = List(vec![Text("ld".into())]);
            let (head, args) = read(core);
            *head = c("#map.get");
            args[2] = Text("ld".into());
            args[3] = call("#list.here", [Text("ld".into()), List(vec![])]);
            args.insert(0, keys);
        },
        "expected KnownMap",
    );
    reject(
        r#"f : Packages ["cc"] -> Maybe Drv
f = p => p["cc"]"#,
        |core| probe(core)[0] = c("Nat"),
        "expected KnownMap",
    );
    let replace = r#"f : Packages ["cc"] -> Packages ["cc"]
f = p => override p { cc = p.cc }"#;
    let field = |k: &str| call("#product.Field", [Text(k.into()), c("#product.Empty")]);
    for (slot, bad) in [
        (0, field("ld")), // keep the original membership proof
        (0, c("#product.Empty")),
        (1, c("Nat")),
        (2, List(vec![Text("ld".into())])),
        (5, Record(Fields::from([("cc".into(), Nat(1u8.into()))]))),
    ] {
        reject(
            replace,
            |core| {
                let (head, args) = read(core);
                assert_eq!(*head, c("#map.replace"));
                assert_eq!(args[0], field("cc"));
                args[slot] = bad;
            },
            "expected",
        );
    }
    // A matching label list alone is insufficient. Forge a well-typed Wrap
    // whose payload uses another label or a different element type. Replay
    // must require the computed payload even with the original proof intact.
    for (key, ty) in [("ld", c("Drv")), ("cc", c("Nat"))] {
        reject(
            replace,
            |core| {
                let args = read(core).1;
                let App(_, wrap) = &args[5] else { panic!() };
                let App(_, cons) = &wrap[2] else { panic!() };
                let value = if ty == c("Nat") {
                    Nat(1u8.into())
                } else {
                    cons[3].clone()
                };
                args[5] = forged_row("cc", key, ty, value);
            },
            "expected",
        );
    }
}

#[test]
fn recursor_metadata_must_match_constructor_fields() {
    reject(
        "Tree ::= { Leaf : Nat -> Tree; Node : Tree -> Tree -> Tree; }",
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
        "expected",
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
    prelude.kernel().recheck(&core.submission(&p)).unwrap();
    for &name in names {
        let mut kernel = prelude.kernel();
        assert!(!kernel.environment().defs.contains_key(name));
        kernel.environment().globals.remove(name).unwrap();
        let d = kernel.recheck(&core.submission(&p)).expect_err(name);
        assert!(d.message.contains(name), "{name}: {d:?}");
    }
}

#[test]
fn list_terms_apply_the_sealed_introduction_and_projection_lemmas() {
    requires_lemmas(
        r#"needed : Requires ["ld", "cc"] ["cc", "as", "ld"]
needed = evidence
pick : (p : Nat -> Prop) -> All p [1, 2, 3] -> p 3
pick = p => all => evidence"#,
        &[
            "#list.here",
            "#list.weakenBlocks",
            "#list.empty",
            "#list.prepend",
            "#list.head",
            "#list.suffixBlocks",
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
    let kernel = env.kernel();
    env.elaborate(&program);
    assert!(env.report.errors.is_empty(), "{:?}", env.report.errors);
    kernel.recheck(&env.submission(&program)).unwrap();
}

#[test]
fn a_forged_role_or_certificate_cannot_erase_a_data_argument() {
    reject(
        "f : List Bool -> List Bool\nf = xs => xs",
        |core| {
            let Lam(_, _, body) = core.defs.get_mut("f").unwrap() else {
                panic!()
            };
            **body = Certificate(1);
            core.globals.get_mut("f").unwrap().role = Role::Theorem;
            core.proof_terms.insert(1, c("ListNil"));
        },
        "compressed evidence",
    );
}

#[test]
fn order_replay_rejects_false_comparisons_and_mismatched_premises() {
    for (op, x, y) in [(">", 2u8, 2u8), ("<", 3, 2), (">=", 1, 2), ("<=", 1, 0)] {
        reject(
            "ok : 2 > 1\nok = evidence",
            |core| {
                let ty = call(op, [Term::Nat(x.into()), Term::Nat(y.into())]);
                core.signatures.insert("ok".into(), ty.clone());
                core.globals.get_mut("ok").unwrap().ty = ty;
            },
            "expected",
        );
    }
    reject(
        "both : (x : Nat) -> (y : Nat) -> (x > 0) -> (y > 0) -> Nat\nboth = x => y => hx => hy => 42 / (x * y)",
        |core| {
            let mut body = core.defs.get_mut("both").unwrap();
            while let Lam(_, _, b) = body {
                body = b;
            }
            let App(_, args) = body else { panic!() };
            let App(head, proofs) = &mut args[2] else {
                panic!()
            };
            assert_eq!(**head, c("#order.product"));
            proofs[3] = proofs[2].clone();
        },
        "expected",
    );
}

#[test]
fn proof_replay_does_not_repeat_search() {
    replace(
        "main = 8 / 2",
        call("divide", [Nat(8u8.into()), Nat(2u8.into()), c("#proof")]),
        "cannot establish evidence",
    );
    replace("main = 1", Certificate(999), "compressed evidence");
    replace(
        "main = 1",
        Lam(1, "ignored".into(), Box::new(Nat(1u8.into()))).app(Certificate(999)),
        "proof needs an expected proposition",
    );
    reject(
        r#"p : Member "cc" ["ld", "cc"]
p = evidence"#,
        |core| {
            core.defs.insert(
                "p".into(),
                call(
                    "#list.here",
                    [Text("ld".into()), List(vec![Text("cc".into())])],
                ),
            );
        },
        "expected Member",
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
    let src = include_str!("../../../../tests/equality.nk");
    reject(
        src,
        |core| {
            let mut body = core.defs.get_mut("join").unwrap();
            while let Lam(_, _, b) = body {
                body = b;
            }
            let App(head, args) = body else { panic!() };
            assert_eq!(**head, c("trans"));
            assert!(args[5].references_global("sym"));
            args.swap(4, 5);
        },
        "expected",
    );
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
    let tree = "Tree ::= { Leaf : Nat -> Tree; Node : Tree -> Tree -> Tree; }";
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
        "Tree ::= { Leaf : Nat -> Tree; }",
        |core| {
            core.globals.get_mut("Leaf").unwrap().ty = arrow(arrow(c("Tree"), c("Nat")), c("Tree"));
        },
        "strictly positive",
    );
    reject(
        "Box ::= a => { Wrap : a -> Box a; }",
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
        src.replace(
            "NatZero : Nat; NatSucc : Nat -> Nat;",
            "NatSucc : Nat -> Nat; NatZero : Nat;",
        ),
        src.replace("ListCons : a ->", "ListCons : Nat ->"),
        src.replace("Just : a ->", "Just : Nat ->"),
    ] {
        assert_ne!(changed, src, "expected to change a prelude constructor");
        let mut base = Checker {
            builtin: true,
            ..Checker::default()
        };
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
fn only_bootstrap_can_supply_payload_layouts() {
    let mut base = Checker::default();
    base.prelude();
    let program = bundled("pick : Nat -> Nat -> Nat\npick = a => b => a\nmain = pick 1 2").unwrap();
    let mut core = base.prelude_context();
    core.elaborate(&program);
    assert!(core.report.errors.is_empty());
    core.erased_prefixes.clear();
    core.erased_prefixes.insert("pick".into(), 1);
    core.erased_prefixes.insert("cast".into(), 0);
    core.host_layouts.clear();
    core.host_layouts.insert("pick".into(), vec![false, true]);
    core.list_operations.clear();
    let result = base.kernel().recheck(&core.submission(&program)).unwrap();
    assert_eq!(result.list_operations, base.list_operations);
    assert_eq!(result.host_layouts, base.host_layouts);
    assert_eq!(result.erased_prefixes, base.erased_prefixes);
    assert_eq!(result.erased_prefixes.len(), 5);
    for (name, n) in [
        ("transport", 5),
        ("rewrite", 5),
        ("cast", 3),
        ("#index.pull", 5),
        ("#index.pullProof", 5),
    ] {
        assert_eq!(result.erased_prefixes[name], n, "{name}");
        assert!(!result.host_layouts.contains_key(name));
    }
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
    replace(
        "main = 7",
        call("#subst", original[..6].iter().cloned()),
        "unknown or malformed primitive",
    );
    replace(
        "main = 7",
        call("#subst", original).app(c("True")),
        "unknown or malformed primitive",
    );
}

#[test]
fn schema_selection_uses_the_source_type_and_the_destination_label() {
    let mut prelude = Checker::default();
    prelude.prelude();
    let mut kernel = prelude.kernel();
    let select = |source: &str, target: &str| {
        call(
            "#row.select",
            [
                Row(Fields::from([
                    ("old".into(), c("Nat")),
                    ("new".into(), c("Bool")),
                ])),
                Text(source.into()),
                Text(target.into()),
            ],
        )
    };
    for (source, ty) in [
        ("old", Some(c("Nat"))),
        ("new", Some(c("Bool"))),
        ("absent", None),
    ] {
        let term = select(source, "new");
        assert_eq!(kernel.infer(&term).unwrap(), c("Schema"));
        let fields = ty.into_iter().map(|v| ("new".into(), v)).collect();
        assert_eq!(kernel.environment().nf(&term), Row(fields));
    }
    let value = Record(Fields::from([("new".into(), Nat(7u8.into()))]));
    for (source, target, valid) in [
        ("old", "new", true),
        ("new", "new", false),
        ("absent", "new", false),
        ("old", "other", false),
    ] {
        let ty = call("Record", [select(source, target)]);
        assert_eq!(
            kernel.check(&value, &ty).is_ok(),
            valid,
            "{source} -> {target}"
        );
    }
}

#[test]
fn selecting_through_a_patch_keeps_both_labels_and_never_guesses_absence() {
    let mut env = Checker::default();
    env.prelude();
    let base = Local(env.id(), "s".into());
    let unknown = Local(env.id(), "key".into());
    let singleton = |key: &str| Row(Fields::from([(key.into(), c("Nat"))]));
    let keys = List(vec![Text("old".into())]);
    let patch = call(
        "#row.write",
        [base.clone(), singleton("old"), keys.clone(), keys],
    );
    let select = |row, source| call("#row.select", [row, source, Text("new".into())]);
    assert_eq!(
        env.nf(&select(patch.clone(), Text("old".into()))),
        singleton("new")
    );
    let other = Text("other".into());
    assert_eq!(
        env.nf(&select(patch.clone(), other.clone())),
        env.nf(&select(base, other))
    );
    let stuck = env.nf(&select(patch, unknown.clone()));
    assert_eq!(stuck.named().0, "#row.write");
    assert!(stuck.any(&|t| t == &unknown));
    let keys = call("#row.schemaKeys", [stuck]);
    assert_eq!(env.nf(&keys), keys);
}

#[test]
fn schema_replay_checks_the_observation_not_the_predicate_name() {
    // A selection describes a schema, not a way to extract a value. Give
    // the function that value explicitly. Projection still needs transport
    // along the correct local equation to expose a concrete singleton.
    reject_program(
        schema_case(
            r#"get : @{s : Schema} -> ?{h : HasField s "x" Nat} -> Record (select s "x" "x") -> Nat
get = r => (transport Record h r).x"#,
        ),
        |core| {
            let mut body = core.defs.get_mut("get").unwrap();
            while let Lam(_, _, rest) = body {
                body = rest;
            }
            let Proj(record, _) = body else { panic!() };
            let App(_, args) = &**record else { panic!() };
            **record = args[5].clone();
        },
        "invalid projection",
    );

    for (domain, key) in [("s", "x"), ("t", "y")] {
        let src = format!(
            r#"read : @{{s : Schema}} -> @{{t : Schema}} -> ?{{HasField {domain} "{key}" Nat}} -> ?{{h : HasField t "x" Nat}} -> Record (select t "x" "x") -> Nat
read = r => (transport Record h r).x"#
        );
        reject_program(
            schema_case(&src),
            |core| {
                assert!(core.proof_terms.is_empty());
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
                assert_eq!(**head, c("transport"));
                assert_eq!(args[4], vars[3]);
                args[4] = vars[2].clone();
            },
            "expected #row.write",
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
    let kernel = env.kernel();
    env.elaborate(&use_it);
    assert!(env.report.errors.is_empty(), "{:?}", env.report.errors);
    assert!(env.defs["f"].references_global("pass"));
    kernel.recheck(&env.submission(&use_it)).unwrap();
}

#[test]
fn node_checks_the_environment_product_and_its_actual_keys() {
    let src = r#"main = drv { name = "base", system = "os", builder = "cmd", args = [], env = { OK = "ok" } }"#;
    // Try both the checked adapter and a direct host application with the
    // same certificates. Bypassing the adapter must not bypass the policy.
    let inputs = |core: &mut Checker, raw: bool| {
        let main = core.defs.get_mut("main").unwrap();
        let ("#nix.environment", [layout, keys, spec]) = main.named() else {
            panic!()
        };
        assert_eq!(
            *layout,
            call("#product.Field", [Text("OK".into()), c("#product.Empty")])
        );
        if raw {
            let mut spec = spec.clone();
            *main = call(
                "#nix.node",
                [
                    layout.clone(),
                    keys.clone(),
                    product_field(&mut spec, "name").clone(),
                    product_field(&mut spec, "system").clone(),
                    product_field(&mut spec, "builder").clone(),
                    product_field(&mut spec, "args").clone(),
                    product_field(&mut spec, "env").clone(),
                    c("Nothing").app(c("Text")),
                    List(vec![Text("out".into())]),
                ],
            );
        }
    };
    for raw in [false, true] {
        for key in ["out", "__private"] {
            reject(
                src,
                |core| {
                    inputs(core, raw);
                    let App(_, xs) = core.defs.get_mut("main").unwrap() else {
                        panic!()
                    };
                    xs[0] = call("#product.Field", [Text(key.into()), c("#product.Empty")]);
                    if raw {
                        // Even if the product agrees with the new layout,
                        // the old proof must not authorize this key.
                        xs[6] = forged_row(key, key, c("Text"), Text("ok".into()));
                    }
                },
                "expected",
            );
        }
        // Keep the label index and its proof intact. Neither a legacy record
        // nor a forged Wrap with a different cell key or type can pass.
        for bad in [
            forged_row("OK", "out", c("Text"), Text("ok".into())),
            forged_row("OK", "OK", c("Nat"), Nat(1u8.into())),
            Record(Fields::from([("OK".into(), Text("ok".into()))])),
        ] {
            reject(
                src,
                |core| {
                    inputs(core, raw);
                    let App(_, xs) = core.defs.get_mut("main").unwrap() else {
                        panic!()
                    };
                    let env = if raw {
                        &mut xs[6]
                    } else {
                        product_field(&mut xs[2], "env")
                    };
                    *env = bad;
                },
                "expected",
            );
        }
    }
}

#[test]
fn partial_index_solutions_cannot_remove_a_coverage_obligation() {
    let src = r"Tag : Nat -> Nat -> Type
Tag ::= {
  Known : @{n : Nat} -> Tag n n;
  Other : @{m : Nat} -> @{k : Nat} -> (k === 1) -> Tag m (k - 1);
}
pick : Tag 0 0 -> Nat
pick = \{ Known => 0; _ => 1; }
one : 1 === 1
one = Refl
main = pick (Other one)";
    let mut base = Checker::default();
    base.prelude();
    let checked = base.checked_library(&bundled(src).unwrap()).unwrap();
    assert_eq!(checked.nf(&c("main")), Nat(1u8.into()));
    let missing = bundled(&src.replace("_ => 1;", "")).unwrap();
    let mut env = base.prelude_context();
    env.elaborate(&missing);
    assert!(
        env.report
            .errors
            .iter()
            .any(|e| e.message.contains("non-exhaustive")),
        "{:?}",
        env.report.errors
    );
}

#[test]
fn folds_are_checked_constant_motive_adapters() {
    let mut base = Checker::default();
    base.prelude();
    let src = r"Tree ::= a => { Leaf : a -> Tree a; Fork : Tree a -> Nat -> Tree a -> Tree a; }
D : Nat -> Type
D ::= { Z : D 0; S : @{n : Nat} -> D n -> D (n + 1); }
count : @{n : Nat} -> D n -> Nat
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
        "residual recursion",
    );
}

fn assert_product_history(body: &Term, constructor: &str) {
    assert!(body.references_global("#product.Wrap"));
    assert!(body.references_global(constructor));
    assert!(!body.references_global("Record"));
    assert!(!body.any(&|t| matches!(t, Case(..) | Record(..) | Row(..) | Proj(..))));
}

#[test]
fn history_slots_are_ordinary_checked_projections() {
    reject(
        include_str!("../../../../tests/descent.nk"),
        |core| {
            let route = &core.defs["route"];
            assert_product_history(route, "#product.Cons");
            fn corrupt(t: &Term) -> Term {
                if let ("#product.first", [_, args @ ..]) = t.named() {
                    return args
                        .iter()
                        .cloned()
                        .fold(c("#product.first").app(Text("absent".into())), Term::app);
                }
                t.map_children(corrupt)
            }
            let changed = corrupt(route);
            assert_ne!(&changed, route);
            core.defs.insert("route".into(), changed);
        },
        "expected",
    );
}

#[test]
fn successor_handlers_cannot_assume_the_refined_index() {
    let src = r"D : Nat -> Type
D ::= { Z : D 0; S : @{n : Nat} -> D n -> D (n + 1); }
prev : @{n : Nat} -> D (n + 1) -> D n
prev = \{ S x => x; }";
    // Neither equality is reflexive inside the recursor's handler, even
    // though the extra argument supplied at the call site is reflexivity.
    for name in ["#index.absurd", "#index.cancel"] {
        reject(
            src,
            |core| {
                let body = &core.defs["prev"];
                assert!(!body.any(&|x| matches!(x, Case(..))));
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
                let changed = corrupt(body, name);
                core.defs.insert("prev".into(), changed);
            },
            "cannot establish evidence",
        );
    }
}

// Both fixtures have two paths. Rebuild a well-typed projection of the
// child instead of the grandchild, including the correct product indices.
fn read_child(t: &Term) -> Term {
    if let ("#product.first" | "#product.proof", [Text(k), _, _, cells, args @ ..]) = t.named()
        && k == "#result[0]"
        && let ("#product.unpack", [keys, payload, table]) = cells.named()
    {
        let row = call("#product.Row", [keys.clone(), payload.clone()]);
        let (child, _) = Checker::product_read(table.clone(), &row, "#result[]").unwrap();
        return args.iter().cloned().fold(child, Term::app);
    }
    t.map_children(read_child)
}

#[test]
fn dependent_history_rejects_the_wrong_existing_projection() {
    reject(
        include_str!("../../../../tests/dependent-descent.nk"),
        |core| {
            for name in ["make", "copy", "withProof"] {
                let body = &core.defs[name];
                assert_product_history(body, "#product.Cons");
                assert!(!body.references_global(name));
            }
            let changed = read_child(&core.defs["make"]);
            assert_ne!(changed, core.defs["make"]);
            core.defs.insert("make".into(), changed);
        },
        "expected D",
    );
}

#[test]
fn proof_history_cannot_read_the_child_instead_of_the_grandchild() {
    reject(
        include_str!("../../../../tests/proof-descent.nk"),
        |core| {
            let body = &core.defs["lengthProof"];
            assert!(body.references_global("inductD"));
            for helper in ["#history.Hidden", "#history.hide", "#history.bind"] {
                assert!(body.references_global(helper));
            }
            assert_product_history(body, "#product.Prove");
            let changed = read_child(body);
            assert_ne!(&changed, body);
            core.defs.insert("lengthProof".into(), changed);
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
            let changed = corrupt(body);
            core.defs.insert("back".into(), changed);
        },
        "expected",
    );
}

#[test]
fn reduced_replay_checks_nested_index_witnesses_without_the_source_refinements() {
    reject(
        include_str!("../../../../tests/coverage.nk"),
        |core| {
            let body = &core.defs["pick"];
            assert!(body.references_global("#index.cancel"));
            assert!(body.references_global("#index.absurd"));
            assert!(!body.any(&|t| matches!(t, Case(..) | Certificate(_))));
            // The inner D m handler needs m === 0, not just m + 1 === 1.
            fn corrupt(t: &Term) -> Term {
                if t.named().0 == "#index.cancel" {
                    return c("#proof");
                }
                t.map_children(corrupt)
            }
            let changed = corrupt(body);
            core.defs.insert("pick".into(), changed);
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
    assert_eq!(core.defs["p"], c("#proof"));
    core.defs.insert("p".into(), Certificate(1));
    core.proof_terms.insert(1, c("#proof"));
    let error = base.kernel().recheck(&core.submission(&p)).unwrap_err();
    assert!(error.message.contains("compressed evidence"));
    core.defs.insert("p".into(), c("#proof"));
    core.proof_terms.clear();
    base.kernel().recheck(&core.submission(&p)).unwrap();
}

#[test]
fn type_elimination_rechecks_eligibility_and_fixed_result() {
    reject(
        "Box ::= { Pack : @{a : Type} -> a -> Box; }",
        |core| {
            assert!(!core.recursors.contains_key("#familyTable.Box"));
            core.global(
                "#familyTable.Box",
                arrow(c("Box"), arrow(c("Nat"), c("Type"))),
                None,
            );
        },
        "unsafe type elimination",
    );
    reject(
        "Tree ::= { Leaf : Tree; Node : Tree -> Tree; }",
        |core| {
            let ty = &mut core.globals.get_mut("#familyTable.Tree").unwrap().ty;
            let (node, _) = binder(ty, 1);
            *binder(node, 1).0 = c("Type");
        },
        "invalid eliminator",
    );
    reject(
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
    reject(
        "Tree ::= { Leaf : Tree; Node : Tree -> Tree; }",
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
    reject(
        &src,
        |core| {
            let App(head, args) = core.defs.get_mut("p").unwrap() else {
                panic!()
            };
            assert_eq!(**head, c("#list.weakenBlocks"));
            let List(chunk) = &mut args[2] else { panic!() };
            let List(first) = &mut chunk[0] else { panic!() };
            first[0] = Text("different".into());
        },
        "expected Member",
    );
}

#[test]
fn dependent_laws_do_not_authorize_reflexivity_in_replay() {
    reject(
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
            assert_eq!(**head, c("#index.pull"));
            args[4] = c("#proof");
        },
        "cannot establish evidence",
    );
}

#[test]
fn family_history_distinguishes_nonfirst_children_and_longer_paths() {
    let src = r"Tree ::= { Tip : Tree; Fork : Tree -> Tree -> Tree; }
Pick : Tree -> Type
Pick = \{
  Tip => Nat;
  Fork (Fork _ (Fork x _)) _ => List (Pick x);
  Fork _ _ => Bool;
}
first : Pick (Fork (Fork Tip (Fork Tip Tip)) Tip)
first = [7]
second : Pick (Fork (Fork Tip (Fork (Fork Tip Tip) Tip)) Tip)
second = [True]";
    let mut base = Checker::default();
    base.prelude();
    let checked = base.checked_library(&bundled(src).unwrap()).unwrap();
    let body = &checked.defs["Pick"];
    assert!(body.references_global("#familyTable.Tree"));
    assert!(!body.any(&|x| matches!(x, Record(_) | Proj(..) | Case(..))));
    for (name, ty) in [("first", "Nat"), ("second", "Bool")] {
        assert_eq!(checked.nf(&checked.globals[name].ty), c("List").app(c(ty)));
    }
}

#[test]
fn a_corrupt_table_cannot_return_the_universe() {
    reject(
        include_str!("../../../../tests/families.nk"),
        |core| {
            fn corrupt(t: &Term) -> Term {
                if let ("#history.push", [Lam(id, ..), next]) = t.named() {
                    return call(
                        "#history.push",
                        [Lam(*id, String::new(), Box::new(c("Type"))), next.clone()],
                    );
                }
                t.map_children(corrupt)
            }
            let body = corrupt(&core.defs["Alternating"]);
            core.defs.insert("Alternating".into(), body);
        },
        "expected Type",
    );
}

#[test]
fn replay_locals_and_let_values_are_scoped_even_on_failure() {
    let mut base = Checker::default();
    base.prelude();
    let mut k = base.kernel();
    let bad = Lam(
        1,
        "x".into(),
        Box::new(Lam(2, "y".into(), Box::new(c("True"))).app(Local(1, "x".into()))),
    );
    assert!(k.check(&bad, &arrow(c("Nat"), c("Nat"))).is_err());
    assert!(k.locals_empty());
    assert!(k.environment().let_values.is_empty());
}

#[test]
fn substitution_requires_the_payload_at_the_witness_carrier() {
    // Both empty lists have the same compact normal form. The second
    // witness still cannot be used for the premise at List Nat.
    let mut base = Checker::default();
    base.prelude();
    let mut k = base.kernel();
    let list = |a| c("List").app(c(a));
    let eq = |a, x| call("=", [list(a), List(vec![]), x]);
    let (_, xs) = k.bind("xs", &list("Nat"));
    let goal = eq("Nat", xs.clone());
    let (_, h) = k.bind("h", &goal);
    let (_, other) = k.bind("other", &eq("Bool", List(vec![])));
    let id = k.environment().id();
    let motive = Lam(
        id,
        String::new(),
        Box::new(eq("Nat", Local(id, String::new()))),
    );
    let step = call(
        "#subst",
        [list("Nat"), List(vec![]), xs, c("Prop"), motive, h],
    );
    k.check(&step.clone().app(c("#proof")), &goal).unwrap();
    assert!(k.check(&step.app(other), &goal).is_err());
}

#[test]
fn large_carrier_substitutions_follow_the_supplied_direction() {
    let mut base = Checker::default();
    base.prelude();
    let mut k = base.kernel();
    let carrier = arrow(c("Type"), c("Type"));
    let (_, x) = k.bind("x", &carrier);
    let (_, y) = k.bind("y", &carrier);
    let eq = |a: &Term, b: &Term| call("=", [carrier.clone(), a.clone(), b.clone()]);
    let (_, xy) = k.bind("xy", &eq(&x, &y));
    let (_, yx) = k.bind("yx", &eq(&y, &x));
    for (a, b, h) in [(&x, &y, xy), (&y, &x, yx)] {
        let id = k.environment().id();
        let motive = Lam(
            id,
            String::new(),
            Box::new(eq(&Local(id, String::new()), a)),
        );
        let proof = call(
            "#subst",
            [
                carrier.clone(),
                a.clone(),
                b.clone(),
                c("Prop"),
                motive,
                h,
                c("#proof"),
            ],
        );
        for left in [&x, &y] {
            for right in [&x, &y] {
                assert_eq!(
                    k.check(&proof, &eq(left, right)).is_ok(),
                    left == b && right == a
                );
            }
        }
    }
}

#[test]
fn manifest_proofs_share_suffixes_instead_of_repeating_them() {
    // The old grouped tree exceeded the proof budget on this input.
    let n = 6000;
    let src = format!(
        "p : Member \"k\" [{}\"k\"]\np = evidence",
        "\"z\", ".repeat(n)
    );
    let v = verify(bundled(&src).unwrap()).unwrap();
    let body = &v.definitions()["p"];
    assert!(body.references_global("#list.blocks"));
    fn texts(t: &naktam_core::term::Code) -> usize {
        let mut count = usize::from(matches!(t, naktam_core::term::Code::Text(_)));
        t.children(|x| count += texts(x));
        count
    }
    assert!(texts(body) <= 4 * n);
}

#[test]
fn replay_rejects_forged_store_handles_and_changed_input_kinds() {
    use naktam_core::StoreInput;
    replace(
        "main = 1",
        call("#nix.render", [Text("/nix/store/data".into())]),
        "expected Store",
    );
    replace(
        "main = 1",
        call("output", [Text("fake".into()), Text("out".into())]),
        "expected Drv",
    );
    let mut base = Checker::default();
    base.prelude();
    let mut p = bundled("main = inputs => inputs").unwrap();
    p.keys = vec!["data".into(), "tool".into()];
    p.stores.insert("data".into(), StoreInput::Direct);
    let mut core = base.prelude_context();
    core.elaborate(&p);
    base.kernel().recheck(&core.submission(&p)).unwrap();
    p.stores.insert("tool".into(), StoreInput::Direct);
    let error = base.kernel().recheck(&core.submission(&p)).unwrap_err();
    assert!(
        error.message.contains("Drv") && error.message.contains("Store"),
        "{error:?}"
    );
}

#[test]
fn mixed_entry_checks_slot_identity_and_confines_handles_to_the_argument() {
    use naktam_core::StoreInput;
    let mut p = bundled("main = p => p\nafter : Store -> Store\nafter = x => x").unwrap();
    p.keys = vec!["src".into(), "tool".into(), "headers".into()];
    p.stores.insert("src".into(), StoreInput::Direct);
    p.stores
        .insert("headers".into(), StoreInput::Selected("dev".into()));
    let mut base = Checker::default();
    base.prelude();
    let mut core = base.prelude_context();
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    let env = base.kernel().recheck_library(&core.submission(&p)).unwrap();
    assert!(!env.globals.keys().any(|k| k.starts_with("#input:")));
    assert!(!core.defs["main"].any(&|t| matches!(t, Row(_) | Record(_) | Proj(..))));
    let ("main", [arg]) = core.entry.as_ref().unwrap().named() else {
        panic!()
    };
    let mut arg = arg.clone();
    for (k, i) in [("headers", 2), ("src", 0), ("tool", 1)] {
        assert_eq!(*product_field(&mut arg, k), c(&format!("#input:{i}")));
    }
    // Canonical syntax alone is not a certificate. Replay still needs the
    // checked constructor declaration, and slots cannot shadow a seed name.
    let mut missing = base.kernel();
    missing.environment().globals.remove("#product.Wrap");
    let d = missing.recheck(&core.submission(&p)).unwrap_err();
    assert!(
        d.message
            .contains("unknown or malformed primitive `#product.Wrap`"),
        "{d:?}"
    );
    let mut collision = base.kernel();
    collision
        .environment()
        .globals
        .insert("#input:1".into(), c("Drv"));
    let d = collision.recheck(&core.submission(&p)).unwrap_err();
    assert!(d.message.contains("reserved input slot"), "{d:?}");
    // Even an exchange of fields with identical types changes the wiring.
    let mut swapped = arg.clone();
    *product_field(&mut swapped, "headers") = c("#input:0");
    *product_field(&mut swapped, "src") = c("#input:2");
    let mut absent = arg.clone();
    *product_field(&mut absent, "tool") = c("#input:3");
    for wrong in [swapped, absent, c("#inputs"), Record(Fields::new())] {
        core.entry = Some(call("main", [wrong]));
        let d = base.kernel().recheck(&core.submission(&p)).unwrap_err();
        assert!(d.message.contains("invalid mixed input argument"), "{d:?}");
    }
    core.entry = Some(call("main", [arg]));
    p.keys.swap(0, 2);
    let d = base.kernel().recheck(&core.submission(&p)).unwrap_err();
    assert!(d.message.contains("invalid mixed input argument"), "{d:?}");
    p.keys.swap(0, 2);
    // The following declaration must never see an entry-only Store.
    let Lam(_, _, body) = core.defs.get_mut("after").unwrap() else {
        panic!()
    };
    **body = c("#input:0");
    let d = base.kernel().recheck(&core.submission(&p)).unwrap_err();
    assert!(d.message.contains("unknown constant `#input:0`"), "{d:?}");
}

#[test]
fn replay_rejects_duplicate_inputs_and_orphan_entries() {
    let mut base = Checker::default();
    base.prelude();
    let mut program = bundled("item = 1").unwrap();
    let mut core = base.prelude_context();
    core.elaborate(&program);
    program.keys = vec!["cc".into(), "cc".into()];
    let err = base
        .kernel()
        .recheck(&core.submission(&program))
        .unwrap_err();
    assert!(err.message.contains("duplicate input"));
    program.keys.clear();
    core.entry = Some(c("item"));
    let err = base
        .kernel()
        .recheck(&core.submission(&program))
        .unwrap_err();
    assert!(err.message.contains("entry without main"));
}

#[test]
fn shared_manifest_tails_are_checked_before_use() {
    let src = format!(
        "p : Member \"k\" [{}\"k\"]\np = evidence",
        "\"z\", ".repeat(260)
    );
    reject(
        &src,
        |core| {
            let App(_, retained) = core.defs.get_mut("p").unwrap() else {
                panic!()
            };
            // Corrupt only the shared binding, leaving both the original
            // membership goal and every theorem application untouched.
            let App(lambda, args) = &mut retained[1] else {
                panic!()
            };
            assert!(matches!(**lambda, Lam(..)));
            assert_eq!(args[0].named().0, "#list.blocks");
            args[0] = List(vec![Text("wrong".into())]);
        },
        "expected Member",
    );
}
