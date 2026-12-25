//! Inventory the admitted environment, not just the contents of selected
//! source files. Adding another path for an opaque global should fail here.
use super::*;

#[test]
fn bootstrap_matches_the_documented_primitive_boundary() {
    let mut env = Checker::default();
    env.prelude();
    for (n, body) in &env.defs {
        assert!(
            !body.any(&|t| matches!(t, Case(..) | Certificate(_))),
            "residual pattern or evidence slot in `{n}`"
        );
        assert!(!body.references_global(n), "self reference in `{n}`");
    }
    let mut actual = BTreeMap::new();
    let mut masks = BTreeMap::new();
    for (name, binding) in &env.globals {
        assert!(
            !binding.ty.any(&|t| matches!(t, Case(..) | Certificate(_))),
            "residual pattern or evidence slot in the type of `{name}`"
        );
        let ordinary = matches!(name.as_str(), "Prop" | "Type")
            || env.defs.contains_key(name)
            || env.families.contains_key(name)
            || env.constructors.contains_key(name)
            || env.recursors.contains_key(name);
        assert_eq!(ordinary, binding.role == Role::Ordinary, "{name}");
        match binding.role {
            Role::Hypothesis => panic!("local fact exported as `{name}`"),
            Role::Ordinary | Role::Predicate | Role::Theorem => continue,
            Role::Primitive => (),
        }
        let (params, _) = inductive::peel(binding.ty.clone());
        let slots: String = params
            .iter()
            .map(|(mode, ..)| match mode {
                Mode::Explicit => 'E',
                Mode::Implicit => 'I',
                Mode::Evidence => 'P',
            })
            .collect();
        masks.insert(
            name.clone(),
            slots.chars().map(|c| c == 'E').collect::<Vec<_>>(),
        );
        actual.insert(
            name.as_str(),
            if slots.is_empty() { "-".into() } else { slots },
        );
    }
    assert_eq!(env.host_layouts, masks);
    let mut documented = BTreeMap::new();
    let table = include_str!("../TRUST.md")
        .split_once("| Primitive | Slots |")
        .unwrap()
        .1;
    for row in table
        .lines()
        .skip(2)
        .take_while(|line| line.starts_with('|'))
    {
        let (name, rest) = row
            .strip_prefix("| `")
            .unwrap()
            .split_once("` | `")
            .unwrap();
        let (slots, reason) = rest.split_once("` | ").unwrap();
        assert!(!reason.trim_end_matches('|').trim().is_empty(), "{name}");
        assert!(
            documented.insert(name, slots.to_owned()).is_none(),
            "duplicate `{name}`"
        );
    }
    assert_eq!(actual, documented);
}

#[test]
fn primitive_signatures_cannot_introduce_proofs() {
    let mut env = Checker::default();
    env.prelude();
    for ty in [
        "0 === 1",
        "(x : Nat) -> x === 0",
        "(r : Prop) -> r",
        "1 > 0",
    ] {
        let file = naktam_syntax::parse(&format!("postulate : {ty}")).unwrap();
        let err = env.assume(&file).unwrap_err();
        assert!(err.to_string().contains("cannot assume a proof"), "{err:#}");
        assert!(!env.globals.contains_key("postulate"));
        assert!(!env.host_layouts.contains_key("postulate"));
    }
}

#[test]
fn failed_interfaces_publish_neither_prefixes_nor_erasure_masks() {
    let mut env = Checker::default();
    env.prelude();
    let mut host_env = env.prelude_context();
    host_env.globals.remove("output");
    host_env.host_layouts.remove("output");
    let host = naktam_syntax::parse("output : Drv -> Text -> Store\nbad : 0 === 1").unwrap();
    let err = host_env.assume(&host).unwrap_err();
    assert!(err.to_string().contains("cannot assume a proof"));
    assert!(!host_env.globals.contains_key("output"));
    assert!(!host_env.host_layouts.contains_key("output"));
    let lib = bundled("ok : 0 === 0\nok = Refl\nnotProof : Nat\nnotProof = 0").unwrap();
    assert!(env.seal(&lib).is_err());
    assert!(!env.globals.contains_key("ok"));
    assert!(!env.globals.contains_key("notProof"));
    let unsigned = bundled("unsigned = 0").unwrap();
    assert!(env.seal(&unsigned).is_err());
}

#[test]
fn sealed_signatures_cannot_be_detached_from_their_replayed_proofs() {
    let mut base = Checker::default();
    base.prelude();
    let p = bundled("ok : 0 === 0\nok = Refl\nagain : 0 === 0\nagain = ok").unwrap();
    let mut lib = base.propose_library(&p).unwrap();
    let batch = base.kernel().recheck_sealed(&lib.submission(&p)).unwrap();
    assert_eq!(batch.exports.len(), 2);
    assert!(batch.exports.iter().all(|ex| ex.theorem));
    lib.defs.insert("again".into(), Nat(0u8.into()));
    assert!(base.kernel().recheck_sealed(&lib.submission(&p)).is_err());
    lib.defs.remove("again");
    assert!(base.kernel().recheck_sealed(&lib.submission(&p)).is_err());
    assert!(!base.globals.contains_key("ok"));
    // Forming an interface with the earlier definition transparent does
    // not suffice: its type must also make sense with that predicate opaque.
    let bad = bundled("Always : Prop\nAlways = 0 === 0\nuseIt : (0 === 0) -> Prop\nuseIt = h => Always\nmore : (h : Always) -> useIt h\nmore = h => Refl").unwrap();
    base.checked_library(&bad).unwrap();
    assert!(base.seal(&bad).is_err());
    assert!(!base.globals.contains_key("Always"));
    let p = bundled("Always : Prop\nAlways = 0 === 0\nmore : Always\nmore = Refl").unwrap();
    base.seal(&p).unwrap();
    assert!(!base.defs.contains_key("Always"));
    assert_eq!(base.nf(&c("Always")), c("Always"));
}

#[test]
fn execution_order_and_manifest_are_replay_outputs() {
    let mut program = bundled("z = 1\na = z\nmain = inputs => a").unwrap();
    program.keys = vec!["zlib".into(), "bash".into()];
    let mut v = verify(program).unwrap();
    // Even stale inspection metadata cannot redirect execution.
    v.program.items.clear();
    v.program.keys.clear();
    assert_eq!(v.input_keys(), ["zlib", "bash"]);
    let names: Vec<_> = v.ordered_definitions().map(|(name, _)| name).collect();
    assert!(names.ends_with(&["z", "a", "main"]));
    assert_eq!(names.iter().collect::<BTreeSet<_>>().len(), names.len());
    for name in v.definitions().keys() {
        let fused = v
            .recursors()
            .get(name)
            .is_some_and(|r| r.kind == Elimination::Fold);
        assert_eq!(names.contains(&name.as_str()), !fused, "{name}");
    }
}

#[test]
fn identity_kinds_are_checked_and_legacy_names_are_not_host_carriers() {
    let mut env = Checker::default();
    env.prelude();
    assert_eq!(
        env.families["#identity.Kind"],
        ["#identity.Artifact", "#identity.Producer"]
    );
    for (name, kind) in [
        ("Store", "#identity.Artifact"),
        ("Drv", "#identity.Producer"),
    ] {
        assert!(interface::primitive(name).is_none());
        assert!(!env.host_layouts.contains_key(name));
        assert_eq!(env.nf(&c(name)), call("#identity.Handle", [c(kind)]));
    }
    assert!(!env.families.contains_key("#identity.Handle"));
}

#[test]
fn host_registry_rejects_extra_missing_or_incompatible_operations() {
    let mut env = Checker::default();
    env.prelude();
    let file = naktam_syntax::parse("another : Text -> Text").unwrap();
    let err = env.assume(&file).unwrap_err();
    assert!(err.to_string().contains("unclassified primitive"));
    assert!(!env.globals.contains_key("another"));
    assert!(!env.host_layouts.contains_key("another"));
    interface::validate(&env.host_layouts).unwrap();
    for (name, slots) in &env.host_layouts {
        let mut bad = env.host_layouts.clone();
        bad.remove(name);
        assert!(interface::validate(&bad).is_err(), "missing {name}");
        if let Some(interface::Primitive::Run(op)) = interface::primitive(name) {
            assert_eq!(slots.iter().filter(|&&b| b).count(), op.operands());
            for i in 0..slots.len() {
                let mut bad = env.host_layouts.clone();
                bad.get_mut(name).unwrap()[i] = !slots[i];
                assert!(interface::validate(&bad).is_err(), "{name} slot {i}");
            }
        }
    }
}

#[test]
fn conversion_requires_a_replayed_primitive_at_full_arity() {
    let mut env = Checker::default();
    env.prelude();
    let test = call("#cmp.hasPrefix", [Text("x".into()), Text("xy".into())]);
    assert_eq!(env.nf(&test), c("True"));
    env.host_layouts.remove("#cmp.hasPrefix");
    assert_eq!(env.nf(&test), test);
    env.host_layouts
        .insert("#cmp.hasPrefix".into(), vec![true; 3]);
    assert_eq!(env.nf(&test), test);
    let output = call("output", [c("d"), Text("dev".into())]);
    assert_eq!(env.nf(&output), output);
}

// Raw, alpha-independent encoding. Display is intentionally unsuitable: it
// hides implicit operands, desugars predicates and abbreviates private names.
fn signature(ty: &Term, scope: &mut Vec<Id>) -> String {
    match ty {
        Const(n) => n.clone(),
        Local(i, _) => format!("${}", scope.iter().rev().position(|j| j == i).unwrap()),
        Pi(mode, i, _, a, b) => {
            let domain = signature(a, scope);
            scope.push(*i);
            let range = signature(b, scope);
            scope.pop();
            let m = match mode {
                Mode::Explicit => "E",
                Mode::Implicit => "I",
                Mode::Evidence => "P",
            };
            format!("({m} {domain} {range})")
        }
        App(f, args) => {
            let items = std::iter::once(&**f)
                .chain(args)
                .map(|x| signature(x, scope))
                .collect::<Vec<_>>();
            format!("({})", items.join(" "))
        }
        Text(label) => format!("{label:?}"),
        List(labels) => {
            let items = labels
                .iter()
                .map(|k| signature(k, scope))
                .collect::<Vec<_>>();
            format!("[{}]", items.join(","))
        }
        _ => panic!("unreviewed assumed type syntax: {ty:?}"),
    }
}

#[test]
fn frozen_primitive_types_and_compact_authorizations() {
    use std::fmt::Write;
    let mut base = Checker::default();
    base.prelude();
    let mut actual = String::new();
    for name in base.host_layouts.keys() {
        let ty = signature(&base.globals[name].ty, &mut vec![]);
        writeln!(
            actual,
            "{name} {:?} {ty}",
            interface::primitive(name).unwrap()
        )
        .unwrap();
    }
    for (name, op) in base.integer_operations() {
        writeln!(actual, "integer {name} {op:?}").unwrap();
    }
    for (name, op) in &base.list_operations {
        writeln!(actual, "list {name} {op:?}").unwrap();
    }
    for (name, slots) in &base.erased_prefixes {
        writeln!(actual, "payload {name} {slots}").unwrap();
    }
    assert_eq!(
        actual,
        include_str!("../../kernel/assumptions.txt"),
        "review assumed types and shortcuts against TRUST.md"
    );
}
