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
