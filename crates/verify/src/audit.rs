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
        if slots.chars().any(|c| c != 'E') {
            masks.insert(
                name.clone(),
                slots.chars().map(|c| c == 'E').collect::<Vec<_>>(),
            );
        }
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
    let host = naktam_syntax::parse("opaqueValue : {a : Type} -> a -> a\nbad : 0 === 1").unwrap();
    assert!(env.assume(&host).is_err());
    assert!(!env.globals.contains_key("opaqueValue"));
    assert!(!env.host_layouts.contains_key("opaqueValue"));
    let lib = bundled("ok : 0 === 0\nok = Refl\nnotProof : Nat\nnotProof = 0").unwrap();
    assert!(env.seal(&lib).is_err());
    assert!(!env.globals.contains_key("ok"));
    assert!(!env.globals.contains_key("notProof"));
    let unsigned = bundled("unsigned = 0").unwrap();
    assert!(env.seal(&unsigned).is_err());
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
