//! No parser, elaborator, bundled prelude, or test-support feature required.
use super::*;

#[test]
fn replay_snapshot_drops_every_transient_value() {
    let mut seed = State::default();
    seed.entry = Some(c("stale"));
    seed.signatures.insert("stale".into(), c("Nat"));
    seed.let_values.insert(7, Nat(1u8.into()));
    seed.text_lists
        .borrow_mut()
        .insert("stale".into(), List(vec![]));
    let kernel = Kernel::new(&seed, BTreeMap::new());
    assert!(kernel.env.entry.is_none());
    assert!(kernel.env.signatures.is_empty());
    assert!(kernel.env.let_values.is_empty());
    assert!(kernel.env.text_lists.borrow().is_empty());
}

#[test]
fn runtime_text_lists_are_not_forced_by_let_replay() {
    // Use the global literal cache to observe unfolding without a large or
    // nonterminating fixture. Checking the local's type needs no elements.
    let ty = call("List", [c("Text")]);
    let mut seed = State::default();
    seed.defs.insert("names".into(), c("items"));
    let items = List(vec![Text("mirror-0".into())]);
    seed.defs.insert("items".into(), items.clone());
    let mut k = Kernel::new(&seed, BTreeMap::from([("names".into(), ty.clone())]));
    let term = Lam(1, "xs".into(), Box::new(Local(1, "xs".into()))).app(c("names"));
    assert_eq!(k.infer(&term).unwrap(), ty);
    assert!(k.env.text_lists.borrow().is_empty());
    // Conversion can still demand the list.
    assert_eq!(k.env.nf(&term), items);
    assert!(k.env.text_lists.borrow().contains_key("names"));
}

#[test]
fn replay_requires_the_submitted_binding_to_fit_its_declared_domain() {
    let globals = BTreeMap::from([("Type".into(), c("#Kind")), ("Nat".into(), c("Type"))]);
    let name = String::from("identity");
    let ty = arrow(c("Nat"), c("Nat"));
    for body in [Local(1, "x".into()), Local(2, "x".into()), c("Nat")] {
        let valid = matches!(body, Local(1, _));
        let term = Lam(1, "x".into(), Box::new(body));
        let result = Kernel::new(&State::default(), globals.clone()).recheck(&Submission {
            headers: vec![Header {
                name_span: 0..0,
                kind: Declaration::Def(&name),
            }],
            keys: &[],
            stores: &Stores::new(),
            types: BTreeMap::from([(name.as_str(), &ty)]),
            signatures: &BTreeMap::new(),
            defs: &BTreeMap::from([(name.clone(), term)]),
            recursors: &BTreeMap::new(),
            entry: None,
        });
        assert_eq!(result.is_ok(), valid);
        if let Ok(code) = result {
            assert_eq!(code.order, [name.clone()]);
            assert_eq!(code.host_bindings().count(), 0);
        }
    }
}

#[test]
fn logical_heads_have_no_partial_or_overapplied_typing_rule() {
    let globals = BTreeMap::from([
        ("Type".into(), c("#Kind")),
        ("Prop".into(), c("Type")),
        ("Nat".into(), c("Type")),
    ]);
    let mut k = Kernel::new(&State::default(), globals);
    let args = [
        c("Nat"),
        Nat(0u8.into()),
        Nat(0u8.into()),
        c("Type"),
        Lam(1, "x".into(), Box::new(c("Nat"))),
        c("#proof"),
        Nat(1u8.into()),
        Nat(2u8.into()),
    ];
    for name in ["=", "#subst", "#proof", "#evidence", "#inputs", "#oracle"] {
        for n in 0..=args.len() {
            let term = call(name, args[..n].iter().cloned());
            assert_eq!(
                k.infer(&term).is_ok(),
                matches!((name, n), ("=", 3) | ("#subst", 7)),
                "{name}/{n}"
            );
        }
    }
    assert!(
        k.check(&c("#proof"), &call("=", args[..3].iter().cloned()))
            .is_ok()
    );
    assert!(k.check(&c("#proof"), &c("Nat")).is_err());
}

fn product(id: Id, domain: Term, range: Term) -> Term {
    Pi(
        Mode::Explicit,
        id,
        String::new(),
        Box::new(domain),
        Box::new(range),
    )
}

fn local(id: Id) -> Term {
    Local(id, String::new())
}

fn equality(n: Term) -> Term {
    call("=", [c("Nat"), n.clone(), n])
}

#[test]
fn application_domains_check_every_argument_and_return_an_instantiated_tail() {
    let globals = BTreeMap::from([("Nat".into(), c("Type")), ("Text".into(), c("Type"))]);
    let mut k = Kernel::new(&State::default(), globals);
    let ty = product(
        1,
        c("Type"),
        product(2, local(1), arrow(equality(local(2)), local(1))),
    );
    let n = Nat(7u8.into());
    let args = [c("Nat"), n.clone(), c("#proof")];
    assert_eq!(
        k.application(ty.clone(), &args[..2]).unwrap(),
        arrow(equality(n), c("Nat"))
    );
    assert_eq!(k.application(ty.clone(), &args).unwrap(), c("Nat"));
    // The third parameter is anonymous and doesn't occur in the result.
    for bad in [
        vec![c("Nat"), Text("wrong domain".into())],
        vec![c("Nat"), Nat(1u8.into()), Nat(2u8.into())],
    ] {
        assert!(k.application(ty.clone(), &bad).is_err());
    }
    // A replacement can expose a new telescope after an anonymous arrow.
    let ty = product(1, c("Type"), arrow(c("Nat"), local(1)));
    assert_eq!(
        k.application(
            ty,
            &[arrow(c("Nat"), c("Nat")), Nat(1u8.into()), Nat(2u8.into())]
        )
        .unwrap(),
        c("Nat")
    );
}

#[cfg(feature = "test-support")]
#[test]
fn dependent_application_census_observes_but_does_not_decide_capture() {
    let mut k = Kernel::new(&State::default(), BTreeMap::new());
    let xs = List(vec![Nat(0u8.into()); 64]);
    let ty = |result| product(1, call("List", [c("Nat")]), product(2, c("Nat"), result));
    for (result, expected_nodes) in [
        (c("Nat"), 0),
        (
            call("=", [call("List", [c("Nat")]), local(1), local(1)]),
            65,
        ),
    ] {
        let ty = ty(result);
        let args = std::slice::from_ref(&xs);
        let plain = k.application(ty.clone(), args).unwrap();
        let (observed, counts) = testing::capture_census(|| k.application(ty, args));
        assert_eq!(observed.unwrap(), plain);
        assert_eq!(counts.compound_checks, 1);
        assert_eq!(counts.value_nodes, 65);
        assert_eq!(counts.value_nodes_if_target, expected_nodes);
    }
    // Even a discarded operand must be checked in full.
    let bad = List(vec![Nat(0u8.into()), Text("bad".into())]);
    assert!(k.application(ty(c("Nat")), &[bad]).is_err());
}

#[test]
fn application_domains_preserve_shadowing_and_open_argument_capture_order() {
    let mut k = Kernel::new(
        &State::default(),
        BTreeMap::from([("Nat".into(), c("Type"))]),
    );
    // Probe a shadowed ID directly: admitted closed types would reject the
    // duplicate, but the domain must still see the outer binding.
    let ty = product(1, c("Type"), product(1, local(1), equality(local(1))));
    let n = Nat(2u8.into());
    assert_eq!(
        k.application(ty, &[c("Nat"), n.clone()]).unwrap(),
        equality(n)
    );

    k.env.fresh.set(100);
    k.locals.push((3, c("Nat")));
    // The second argument is open. A collision in the *remaining* range
    // must be resolved before checking the following lambda (fresh 102).
    let ty = product(
        1,
        c("Type"),
        product(
            2,
            local(1),
            arrow(
                arrow(c("Nat"), c("Nat")),
                product(3, c("Nat"), call("=", [local(1), local(2), local(3)])),
            ),
        ),
    );
    let lambda = Lam(4, String::new(), Box::new(local(4)));
    let result = k.application(ty, &[c("Nat"), local(3), lambda]).unwrap();
    assert_eq!(
        result,
        product(101, c("Nat"), call("=", [c("Nat"), local(3), local(101)]))
    );
    assert_eq!(k.env.fresh.get(), 102);
}

#[test]
#[ignore = "bounded application scaling probe; see docs/DEMAND.md"]
fn telescope_scale() {
    use std::time::Instant;
    // Alternate value and evidence domains. The later proof depends on the
    // preceding value; the result depends on the very first one.
    for pairs in [8, 32, 64, 128] {
        let mut k = Kernel::new(&State::default(), BTreeMap::new());
        let mut ty = equality(local(1));
        for i in (1..=pairs).rev() {
            ty = product(i, c("Nat"), arrow(equality(local(i)), ty));
        }
        let args: Vec<_> = (1..=pairs)
            .flat_map(|i| [Nat(i.into()), c("#proof")])
            .collect();
        let start = Instant::now();
        for _ in 0..8 {
            let result = k.application(ty.clone(), &args).unwrap();
            assert_eq!(result, equality(Nat(1u8.into())));
        }
        eprintln!("pairs={pairs} elapsed_us={}", start.elapsed().as_micros());
    }
}

fn proof_seed() -> Kernel {
    Kernel::new(
        &State::default(),
        BTreeMap::from([
            ("Type".into(), c("#Kind")),
            ("Prop".into(), c("Type")),
            ("Nat".into(), c("Type")),
        ]),
    )
}

#[test]
fn session_matches_fresh_replay_and_never_uses_erased_proof_identity() {
    let mut session = ReplaySession::new(proof_seed());
    let name = "proof".to_owned();
    let ty = equality(Nat(0u8.into()));
    let signatures = BTreeMap::from([(name.clone(), ty.clone())]);
    let defs = BTreeMap::from([(name.clone(), c("#proof"))]);
    let mut core = Submission {
        headers: vec![
            Header {
                name_span: 1..3,
                kind: Declaration::Signature(&name),
            },
            Header {
                name_span: 4..6,
                kind: Declaration::Def(&name),
            },
        ],
        keys: &[],
        stores: &Stores::new(),
        types: BTreeMap::from([(name.as_str(), &ty)]),
        signatures: &signatures,
        defs: &defs,
        recursors: &BTreeMap::new(),
        entry: None,
    };
    for expected in [0, 2] {
        let warm = session.recheck(&core, 2).unwrap();
        let cold = proof_seed().recheck(&core).unwrap();
        assert_eq!(warm.order, cold.order);
        assert_eq!(warm.definition_types, cold.definition_types);
        assert_eq!(warm.definitions, cold.definitions);
        assert_eq!(session.reused_headers(), expected);
    }
    let forged = BTreeMap::from([(name.clone(), Nat(0u8.into()))]);
    core.defs = &forged;
    core.headers[1].name_span = 17..23;
    let bad = |s: &mut ReplaySession, c: &Submission<'_>| {
        let cold = proof_seed().recheck(c).unwrap_err();
        assert_eq!(s.recheck(c, usize::MAX).unwrap_err(), cold);
        assert_eq!(s.reused_headers(), 0);
    };
    bad(&mut session, &core);
    core.defs = &defs;
    // The replay log already holds this head. Detaching just the head
    // must invalidate the signature even when all arguments still alias.
    let mut wrong_head = ty.clone();
    let App(head, _) = &mut wrong_head else {
        unreachable!()
    };
    *std::sync::Arc::make_mut(head) = c("unknown");
    assert!(std::ptr::eq(ty.split().1, wrong_head.split().1));
    let wrong_signatures = BTreeMap::from([(name.clone(), wrong_head.clone())]);
    core.signatures = &wrong_signatures;
    core.types.insert(&name, &wrong_head);
    bad(&mut session, &core);
    core.types.insert(&name, &ty);
    core.signatures = &signatures;
    session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 2);
    // The submitted signature, admitted type and a new proposal can share
    // storage. Changing one endpoint must neither mutate the admission nor
    // let a reflexive proof pass for the new proposition.
    let mut changed = ty.clone();
    let App(_, args) = &mut changed else {
        unreachable!()
    };
    args[2] = Nat(1u8.into());
    let changed_signatures = BTreeMap::from([(name.clone(), changed.clone())]);
    core.signatures = &changed_signatures;
    core.types.insert(&name, &changed);
    bad(&mut session, &core);
    core.types.insert(&name, &ty);
    core.signatures = &signatures;
    session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 2);
    let wrong = BTreeMap::from([(name.clone(), c("Nat"))]);
    core.signatures = &wrong;
    bad(&mut session, &core);
    core.signatures = &signatures;
    core.headers.swap(0, 1);
    bad(&mut session, &core);
    core.headers.swap(0, 1);
    let malformed = BTreeMap::from([(
        name.clone(),
        App(std::sync::Arc::new(c("#proof")), vec![].into()),
    )]);
    core.defs = &malformed;
    bad(&mut session, &core);
    core.defs = &defs;
    // Even an irrelevant map value participates in the whole-batch ID scan.
    let high = Local(Id::MAX, String::new());
    core.types.insert("unused", &high);
    bad(&mut session, &core);
    core.types.remove("unused");
    session.recheck(&core, 2).unwrap();
    assert_eq!(
        session.reused_headers(),
        2,
        "failed edits must not replace the checkpoint"
    );
    let shifted = Local(10, String::new());
    core.types.insert("unused", &shifted);
    session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 0);
    let keys = [String::from("input")];
    core.keys = &keys;
    session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 0);
    let stores = Stores::from([(
        "input".into(),
        naktam_core::StoreInput::Selected("dev".into()),
    )]);
    core.stores = &stores;
    session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 0);
}

#[test]
fn changing_a_dependency_invalidates_the_unchanged_suffix() {
    let mut session = ReplaySession::new(proof_seed());
    let x = "x".to_owned();
    let y = "y".to_owned();
    let nat = c("Nat");
    let ok = BTreeMap::from([(x.clone(), Nat(1u8.into())), (y.clone(), c(&x))]);
    let mut core = Submission {
        headers: vec![
            Header {
                name_span: 0..1,
                kind: Declaration::Def(&x),
            },
            Header {
                name_span: 2..3,
                kind: Declaration::Def(&y),
            },
        ],
        keys: &[],
        stores: &Stores::new(),
        types: BTreeMap::from([(x.as_str(), &nat), (y.as_str(), &nat)]),
        signatures: &BTreeMap::new(),
        defs: &ok,
        recursors: &BTreeMap::new(),
        entry: None,
    };
    session.recheck(&core, 2).unwrap();
    let forward = BTreeMap::from([(x.clone(), c(&y)), (y.clone(), c(&x))]);
    core.defs = &forward;
    assert_eq!(
        session.recheck(&core, 2).unwrap_err(),
        proof_seed().recheck(&core).unwrap_err()
    );
    let other = BTreeMap::from([(x.clone(), Nat(2u8.into())), (y.clone(), c(&x))]);
    core.defs = &other;
    let checked = session.recheck(&core, 2).unwrap();
    assert_eq!(session.reused_headers(), 0);
    assert_eq!(
        checked.definitions,
        proof_seed().recheck(&core).unwrap().definitions
    );
    core.headers.truncate(1);
    assert_eq!(session.recheck(&core, 2).unwrap().order, [x.clone()]);
    assert_eq!(session.reused_headers(), 1);
}

#[test]
fn module_rejoin_checks_transitive_writers_even_after_an_unrelated_hit() {
    let mut session = ReplaySession::new(proof_seed());
    let [side, x, y, lemma] = ["Side.z", "Base.x", "User.y", "Proof.lemma"].map(String::from);
    let nat = c("Nat");
    let one = Nat(1u8.into());
    let claim = call("=", [nat.clone(), c(&y), one.clone()]);
    let defs = BTreeMap::from([
        (x.clone(), one.clone()),
        (y.clone(), c(&x)),
        (lemma.clone(), c("#proof")),
        (side.clone(), one),
    ]);
    let mut core = Submission {
        headers: [&x, &y, &lemma]
            .into_iter()
            .map(|n| Header {
                name_span: 3..5,
                kind: Declaration::Def(n),
            })
            .collect(),
        keys: &[],
        stores: &Stores::new(),
        types: BTreeMap::from([
            (x.as_str(), &nat),
            (y.as_str(), &nat),
            (lemma.as_str(), &claim),
            (side.as_str(), &nat),
        ]),
        signatures: &BTreeMap::new(),
        defs: &defs,
        recursors: &BTreeMap::new(),
        entry: None,
    };
    session.recheck(&core, 4).unwrap();
    core.headers.insert(
        0,
        Header {
            name_span: 0..1,
            kind: Declaration::Def(&side),
        },
    );
    let cold = proof_seed().recheck(&core).unwrap();
    let warm = session.recheck(&core, 4).unwrap();
    assert_eq!(cold.order, warm.order);
    assert_eq!(cold.definitions, warm.definitions);
    assert_eq!(session.reused_headers(), 3);
    let bad = |s: &mut ReplaySession, c: &Submission<'_>| {
        assert_eq!(
            s.recheck(c, 5).unwrap_err(),
            proof_seed().recheck(c).unwrap_err()
        );
        assert_eq!(s.reused_headers(), 0);
    };
    core.headers[3].name_span = 70..88;
    let mut changed = defs.clone();
    changed.insert(x.clone(), Nat(2u8.into()));
    core.defs = &changed;
    bad(&mut session, &core);
    core.defs = &defs;
    core.headers.swap(1, 2);
    bad(&mut session, &core);
    core.headers.swap(1, 2);
    let wrong = BTreeMap::from([(y.clone(), c("Prop"))]);
    core.signatures = &wrong;
    core.headers.insert(
        2,
        Header {
            name_span: 1..2,
            kind: Declaration::Signature(&y),
        },
    );
    bad(&mut session, &core);
    core.headers.remove(2);
    core.headers.remove(0);
    session.recheck(&core, 3).unwrap();
    assert_eq!(session.reused_headers(), 3);
}

#[test]
fn shifted_reservation_does_not_rename_submitted_ids_or_skip_proof_checks() {
    let id = "Lib.id".to_owned();
    let lemma = "Client.lemma".to_owned();
    let mut session = ReplaySession::new(proof_seed());
    let ty = product(1, c("Nat"), c("Nat"));
    let one = Nat(1u8.into());
    let claim = call("=", [c("Nat"), call(&id, [one.clone()]), one]);
    for (reserve, binder, hits) in [(5, 2, 0), (900, 2, 2), (3, 3, 0), (9, 3, 2)] {
        let extra = local(reserve);
        let defs = BTreeMap::from([
            (
                id.clone(),
                Lam(binder, String::new(), Box::new(local(binder))),
            ),
            (lemma.clone(), c("#proof")),
        ]);
        let mut core = Submission {
            headers: [&id, &lemma]
                .into_iter()
                .map(|name| Header {
                    name_span: 5..8,
                    kind: Declaration::Def(name),
                })
                .collect(),
            keys: &[],
            stores: &Stores::new(),
            types: BTreeMap::from([
                (id.as_str(), &ty),
                (lemma.as_str(), &claim),
                ("extra", &extra),
            ]),
            signatures: &BTreeMap::new(),
            defs: &defs,
            recursors: &BTreeMap::new(),
            entry: None,
        };
        let cold = proof_seed().recheck(&core).unwrap();
        let warm = session.recheck(&core, 2).unwrap();
        assert_eq!(cold.definitions, warm.definitions);
        assert_eq!(session.reused_headers(), hits);
        // A new cursor must not authorize either a bad replacement proof
        // or the old proof after a change to the function it reduces.
        let high = local(1000);
        core.types.insert("extra", &high);
        let mut forged = defs.clone();
        forged.insert(lemma.clone(), Nat(0u8.into()));
        core.defs = &forged;
        let check_bad = |s: &mut ReplaySession, core: &Submission<'_>| {
            assert_eq!(
                s.recheck(core, 2).unwrap_err(),
                proof_seed().recheck(core).unwrap_err()
            );
            assert_eq!(s.reused_headers(), 0);
        };
        check_bad(&mut session, &core);
        let mut changed = defs.clone();
        changed.insert(
            id.clone(),
            Lam(binder, String::new(), Box::new(Nat(2u8.into()))),
        );
        core.defs = &changed;
        check_bad(&mut session, &core);
    }
}

#[test]
fn shifted_replay_falls_back_at_seed_and_cursor_bounds() {
    let name = "Lib.id".to_owned();
    let ty = product(1, c("Nat"), c("Nat"));
    let defs = BTreeMap::from([(name.clone(), Lam(2, String::new(), Box::new(local(2))))]);
    let mut seed = proof_seed();
    seed.env
        .defs
        .insert("fixed".into(), Lam(70, String::new(), Box::new(local(70))));
    seed.env
        .globals
        .insert("fixed".into(), product(80, c("Nat"), c("Nat")));
    let mut session = ReplaySession::new(seed);
    for (reserve, hits) in [
        (100, 0),
        (79, 0),
        (80, 0),
        (100, 1),
        (Id::MAX / 2, 0),
        (90, 0),
        (80, 1),
    ] {
        let extra = local(reserve);
        let core = Submission {
            headers: vec![Header {
                name_span: 0..1,
                kind: Declaration::Def(&name),
            }],
            keys: &[],
            stores: &Stores::new(),
            types: BTreeMap::from([(name.as_str(), &ty), ("extra", &extra)]),
            signatures: &BTreeMap::new(),
            defs: &defs,
            recursors: &BTreeMap::new(),
            entry: None,
        };
        session.recheck(&core, 1).unwrap();
        assert_eq!(session.reused_headers(), hits, "base {reserve}");
    }
}

#[test]
fn matching_absolute_cursor_is_not_a_match_at_different_offsets() {
    let mut session = ReplaySession::new(proof_seed());
    let f = "First.f".to_owned();
    let x = "Later.x".to_owned();
    let nat = c("Nat");
    let ty = product(1, nat.clone(), nat.clone());
    let defs = BTreeMap::from([
        (f.clone(), Lam(2, String::new(), Box::new(local(2)))),
        (x.clone(), Nat(0u8.into())),
    ]);
    let mut core = Submission {
        headers: [&f, &x]
            .into_iter()
            .map(|name| Header {
                name_span: 2..4,
                kind: Declaration::Def(name),
            })
            .collect(),
        keys: &[],
        stores: &Stores::new(),
        types: BTreeMap::from([(f.as_str(), &ty), (x.as_str(), &nat)]),
        signatures: &BTreeMap::new(),
        defs: &defs,
        recursors: &BTreeMap::new(),
        entry: None,
    };
    session.recheck(&core, 2).unwrap();
    let env = proof_seed().recheck_library(&core).unwrap();
    // Later.x consumes no private IDs. Arrange for its old absolute
    // cursor to be the new starting point after removing First.f.
    assert!(env.fresh.get() > 2);
    let padding = local(env.fresh.get());
    core.types.insert("padding", &padding);
    core.headers.remove(0);
    session.recheck(&core, 1).unwrap();
    assert_eq!(session.reused_headers(), 0);
    session.recheck(&core, 1).unwrap();
    assert_eq!(session.reused_headers(), 1);
}

#[test]
fn validation_falls_back_to_the_exact_export_decision() {
    let empty = Submission {
        headers: vec![],
        keys: &[],
        stores: &Stores::new(),
        types: BTreeMap::new(),
        signatures: &BTreeMap::new(),
        defs: &BTreeMap::new(),
        recursors: &BTreeMap::new(),
        entry: None,
    };
    // Deliberately inconsistent low-level seeds bypass source checking. A
    // successful replay of the empty submission must not hide export errors.
    let compare = |state: &State, globals: BTreeMap<String, Term>, ok| {
        let seed = || Kernel::new(state, globals.clone());
        let expected = seed().recheck(&empty).map(drop);
        assert_eq!(expected.is_ok(), ok);
        if let Err(error) = &expected {
            assert_eq!(error.message, "residual elaboration term");
        }
        assert_eq!(seed().validate(&empty), expected);
        assert_eq!(ReplaySession::new(seed()).validate(&empty, 0), expected);
    };
    for draft in [Meta(1), Certificate(2), Case((), vec![])] {
        for body in [
            arrow(draft.clone(), c("Nat")),
            c("x").annotated(List(vec![draft.clone()])),
            Lam(1, "x".into(), Box::new(draft.clone())),
            call(
                "#subst",
                [
                    c("T"),
                    c("x"),
                    c("y"),
                    c("Type"),
                    c("P"),
                    draft.clone(),
                    c("value"),
                ],
            ),
        ] {
            let mut state = State::default();
            state.defs.insert("adapter".into(), body);
            compare(&state, BTreeMap::new(), false);
        }
        // Extra globals are not exported. Even an ordered type can normalize
        // away a residual in an annotation, so the scan alone cannot reject.
        let mut state = State::default();
        compare(
            &state,
            BTreeMap::from([("unused".into(), draft.clone())]),
            true,
        );
        state.order.push("x".into());
        compare(
            &state,
            BTreeMap::from([("x".into(), c("Nat").annotated(draft))]),
            true,
        );
        compare(&state, BTreeMap::from([("x".into(), Meta(1))]), false);
    }
}
