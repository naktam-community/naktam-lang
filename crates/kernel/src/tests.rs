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
