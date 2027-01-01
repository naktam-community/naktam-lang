//! Test-only producer for tests/formal/Crosscheck.lean. Emit data, never
//! generated Lean code. Fail on unsupported terms instead of dropping cases.
use super::*;
use naktam_core::compact;
use num_bigint::BigUint;
use std::fmt::Write;

fn encode(t: &Term, scope: &[Id]) -> String {
    use naktam_core::term::Op::*;
    t.canonical(scope)
        .expect("outside logical core")
        .into_iter()
        .map(|op| match op {
            Global(n @ ("Type" | "Prop" | "#Kind" | "Nat" | "#proof")) => n.to_string(),
            Bound(i) => format!("v{i}"),
            Literal(n) => n.to_string(),
            Lam => "lam".into(),
            Pi(Mode::Explicit) => "pi".into(),
            Pi(Mode::Implicit) => "implicit".into(),
            Pi(Mode::Evidence) => "evidence".into(),
            Ann => "ann".into(),
            App => "app".into(),
            Equality => "eq".into(),
            Transport => "transport".into(),
            _ => panic!("outside Lean fragment: {op:?}"),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

// Reuse the canonical encoder on actual exported syntax. Drop only the
// binder metadata (checked separately), without projecting any applications.
fn syntax(t: Code) -> Term {
    match t {
        Const(n) => Const(n),
        Nat(n) => Nat(n),
        Local(i, n) => Local(i, n),
        Lam(b, n, body) => Lam(b.id, n, Box::new(syntax(*body))),
        Pi(m, i, n, a, b) => Pi(m, i, n, Box::new(syntax(*a)), Box::new(syntax(*b))),
        App(f, xs) => App(
            std::sync::Arc::new(syntax(std::sync::Arc::unwrap_or_clone(f))),
            xs.into_iter().map(syntax).collect(),
        ),
        Ann(x, a) => syntax(*x).annotated(syntax(*a)),
        _ => panic!("outside Lean fragment: {t:?}"),
    }
}

fn judgment(out: &mut String, base: &Checker, t: &Term, a: &Term) -> bool {
    assert!(t.closed() && a.closed());
    let mut k = base.kernel();
    k.reserve(highest(t).max(highest(a))).unwrap();
    let ok = k.classifier(a).and_then(|_| k.check(t, a)).is_ok();
    writeln!(out, "check\t{ok}\t{}\t{}", encode(t, &[]), encode(a, &[])).unwrap();
    if ok && t.references_global("#subst") {
        let got = syntax(t.clone().into_code().unwrap());
        writeln!(out, "export\t{}\t{}", encode(t, &[]), encode(&got, &[])).unwrap();
    }
    ok
}

fn usage(out: &mut String, t: &Term) {
    let Lam(binder, ..) = t.clone().into_code().unwrap() else {
        panic!()
    };
    let encoded = encode(t, &[]);
    for i in 0..u8::BITS {
        writeln!(out, "usage\t{i}\t{}\t{encoded}", binder.discards(i)).unwrap();
    }
}

// All subsets of the three list-step arguments, including occurrences
// under binders and in types. A break in the lambda chain stops lookahead.
fn handlers(out: &mut String) {
    let lam = |i, b| Lam(i, "x".into(), Box::new(b));
    for mask in 0..8 {
        let arg = |i: Id| {
            if mask & (1 << (i - 1)) != 0 {
                Local(i, "x".into())
            } else {
                Nat(0u8.into())
            }
        };
        let body = arg(1).app(arg(2)).app(arg(3));
        for t in [
            body.clone(),
            arrow(arg(1), arrow(arg(2), arg(3))),
            c("Nat").annotated(lam(4, body.clone())),
            call("=", [arg(1), arg(2), arg(3)]),
            lam(4, lam(5, arg(3)).app(arg(2))).app(arg(1)),
        ] {
            usage(out, &lam(1, lam(2, lam(3, t))));
        }
        usage(out, &lam(1, lam(2, lam(3, body).annotated(c("Nat")))));
    }
}

// Compare every prefix of the actual masks to the modes in the original
// telescopes. Operand numbers distinguish equal-length but shifted layouts.
fn host_layouts(out: &mut String, base: &Checker) {
    for (name, mask) in &base.host_layouts {
        let (params, _) = inductive::peel(base.globals[name].ty.clone());
        assert_eq!(params.len(), mask.len());
        let mut modes = String::new();
        let mut kept = vec![];
        for (i, (mode, ..)) in params.iter().enumerate() {
            modes.push(match mode {
                Mode::Explicit => 'E',
                Mode::Implicit => 'I',
                Mode::Evidence => 'P',
            });
            if mask[i] {
                kept.push(i.to_string());
            }
            writeln!(out, "host\t{modes}\t{}", kept.join(",")).unwrap();
        }
        if let Some(interface::Primitive::Run(op)) = interface::primitive(name) {
            for i in 0..=mask.len() {
                let mut layouts = base.host_layouts.clone();
                let mut candidate = modes.clone();
                if i < mask.len() {
                    layouts.get_mut(name).unwrap()[i] = !mask[i];
                    candidate.replace_range(i..i + 1, if mask[i] { "I" } else { "E" });
                }
                let ok = interface::validate(&layouts).is_ok();
                writeln!(out, "abi\t{}\t{candidate}\t{ok}", op.operands()).unwrap();
            }
        }
    }
}

// Exercise the independent crate's public declaration path, without a
// frontend or the white-box probe used by open judgments below.
fn standalone(out: &mut String) {
    use naktam_kernel::{Declaration, Header, Kernel, Submission};
    let globals = BTreeMap::from([("Type".into(), c("#Kind")), ("Nat".into(), c("Type"))]);
    let name = String::from("example");
    for id in [1, 17, 815] {
        let var = Local(id, "x".into());
        let identity = Lam(id + 1, "y".into(), Box::new(Local(id + 1, "y".into())));
        let applied = identity
            .annotated(arrow(c("Nat"), c("Nat")))
            .app(var.clone());
        for rhs in [var.clone(), applied, Nat(0u8.into())] {
            let ty = Pi(
                Mode::Explicit,
                id,
                "x".into(),
                Box::new(c("Nat")),
                Box::new(call("=", [c("Nat"), var.clone(), rhs])),
            );
            let term = Lam(id, "x".into(), Box::new(c("#proof")));
            let ok = Kernel::new(&State::default(), globals.clone())
                .recheck(&Submission {
                    headers: vec![Header {
                        name_span: 0..0,
                        kind: Declaration::Def(&name),
                    }],
                    keys: &[],
                    stores: &Stores::new(),
                    types: BTreeMap::from([(name.as_str(), &ty)]),
                    signatures: &BTreeMap::new(),
                    defs: &BTreeMap::from([(name.clone(), term.clone())]),
                    recursors: &BTreeMap::new(),
                    entry: None,
                })
                .is_ok();
            writeln!(
                out,
                "check\t{ok}\t{}\t{}",
                encode(&term, &[]),
                encode(&ty, &[])
            )
            .unwrap();
        }
    }
}

// Ordinary closed equality propositions with explicit headers and proofs.
// Lean checks the proof judgment; header validation has separate Rust tests.
fn sealed(out: &mut String, base: &Checker) {
    use naktam_kernel::{Declaration, Header, Submission};
    let name = String::from("example");
    for x in 0..3u8 {
        for y in 0..3u8 {
            let ty = call("=", [c("Nat"), Nat(x.into()), Nat(y.into())]);
            for term in [c("#proof"), Nat(x.into())] {
                let result = base.kernel().recheck_sealed(&Submission {
                    headers: vec![
                        Header {
                            name_span: 0..0,
                            kind: Declaration::Signature(&name),
                        },
                        Header {
                            name_span: 0..0,
                            kind: Declaration::Def(&name),
                        },
                    ],
                    keys: &[],
                    stores: &Stores::new(),
                    types: BTreeMap::from([(name.as_str(), &ty)]),
                    signatures: &BTreeMap::from([(name.clone(), ty.clone())]),
                    defs: &BTreeMap::from([(name.clone(), term.clone())]),
                    recursors: &BTreeMap::new(),
                    entry: None,
                });
                let ok = result.is_ok();
                if let Ok(batch) = result {
                    assert!(batch.exports[0].theorem);
                    assert_eq!(batch.exports[0].ty, ty);
                }
                writeln!(
                    out,
                    "check\t{ok}\t{}\t{}",
                    encode(&term, &[]),
                    encode(&ty, &[])
                )
                .unwrap();
            }
        }
    }
}

// Project preceding global names to external slots, newest first in Lean.
// A forward or self-reference gets the single out-of-scope slot, never a
// later declaration's body. Global names are not part of the Lean calculus.
fn batch_term(t: &Term, names: &[String], before: usize) -> String {
    fn project(t: &Term, names: &[String], slots: &[Id]) -> Term {
        if let Const(n) = t
            && let Some(i) = names.iter().position(|name| name == n)
        {
            return Local(*slots.get(i + 1).unwrap_or(&slots[0]), n.clone());
        }
        t.map_children(|child| project(child, names, slots))
    }
    let start = highest(t) + 1;
    let slots: Vec<_> = (start..=start + before as Id).collect();
    encode(&project(t, names, &slots), &slots)
}

fn batch(out: &mut String, base: &Checker, entries: &[(&str, Term, Term)]) -> bool {
    use naktam_kernel::{Declaration, Header, Submission};
    let names: Vec<_> = entries.iter().map(|(n, ..)| n.to_string()).collect();
    let mut headers = vec![];
    let mut defs = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    let mut types = BTreeMap::new();
    let mut pairs = vec![];
    for (i, (name, (_, ty, body))) in names.iter().zip(entries).enumerate() {
        for kind in [Declaration::Signature(name), Declaration::Def(name)] {
            headers.push(Header {
                name_span: 0..0,
                kind,
            });
        }
        types.insert(name.as_str(), ty);
        defs.insert(name.clone(), body.clone());
        signatures.insert(name.clone(), ty.clone());
        pairs.push(format!(
            "{};{}",
            batch_term(ty, &names, i),
            batch_term(body, &names, i)
        ));
    }
    let ok = base
        .kernel()
        .recheck_sealed(&Submission {
            headers,
            types,
            keys: &[],
            stores: &Stores::new(),
            signatures: &signatures,
            defs: &defs,
            recursors: &BTreeMap::new(),
            entry: None,
        })
        .is_ok();
    writeln!(out, "batch\t{ok}\t{}", pairs.join("\t")).unwrap();
    ok
}

fn batches(out: &mut String, base: &Checker) {
    for x in 0..3u8 {
        let p = |n: u8| c("Pred").app(Nat(n.into()));
        // Clients see the sealed signatures, not the implementation of Pred.
        let mut sealed = base.prelude_context();
        let declarations = bundled(&format!(
            "Pred : Nat -> Prop\nPred = v => v === {x}\nwitness : Pred {x}\nwitness = Refl"
        ))
        .unwrap();
        let bodies = sealed.seal(&declarations).unwrap();
        let names = [String::from("Pred"), String::from("witness")];
        let pairs = names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                format!(
                    "{};{}",
                    batch_term(&sealed.globals[name].ty, &names, i),
                    batch_term(&bodies[name], &names, i)
                )
            })
            .collect::<Vec<_>>()
            .join("\t");
        for y in 0..3u8 {
            for term in [c("witness"), c("#proof")] {
                let ok = sealed.kernel().check(&term, &p(y)).is_ok();
                assert_eq!(ok, x == y && term == c("witness"));
                writeln!(
                    out,
                    "client\t{ok}\t{}\t{}\t{pairs}",
                    batch_term(&term, &names, names.len()),
                    batch_term(&p(y), &names, names.len())
                )
                .unwrap();
            }
        }
        let v = Local(1, "v".into());
        let predicate = (
            "Pred",
            arrow(c("Nat"), c("Prop")),
            Lam(
                1,
                "v".into(),
                Box::new(call("=", [c("Nat"), v.clone(), Nat(x.into())])),
            ),
        );
        let witness = ("witness", p(x), c("#proof"));
        assert!(!batch(out, base, &[witness.clone(), predicate.clone()]));
        assert!(!batch(
            out,
            base,
            &[predicate.clone(), ("witness", p(x), c("witness"))]
        ));
        for mode in [Mode::Explicit, Mode::Implicit, Mode::Evidence] {
            let keep = (
                "keep",
                Pi(mode, 0, String::new(), Box::new(p(x)), Box::new(p(x))),
                Lam(1, "v".into(), Box::new(v.clone())),
            );
            for y in 0..3u8 {
                let declarations = [
                    predicate.clone(),
                    witness.clone(),
                    keep.clone(),
                    ("client", p(y), c("keep").app(c("witness"))),
                ];
                assert_eq!(batch(out, base, &declarations), x == y);
            }
        }
    }
    // A data definition cannot become an opaque theorem, even when typed.
    assert!(!batch(out, base, &[("value", c("Nat"), Nat(0u8.into()))]));
}

#[test]
fn ordered_batch_replay_checks_dependencies_before_sealing() {
    let mut base = Checker::default();
    base.prelude();
    batches(&mut String::new(), &base);
}

// Freeze judgments at the logical boundary, independently of how the
// frontend fills implicit arguments or constructs reflexivity witnesses.
fn boundary(out: &mut String, base: &Checker) {
    let nat = c("Nat");
    let zero = Nat(0u8.into());
    let eq = call("=", [nat.clone(), zero.clone(), zero.clone()]);
    for mode in [Mode::Explicit, Mode::Implicit, Mode::Evidence] {
        for domain in [&nat, &eq] {
            let ty = Pi(
                mode.clone(),
                3,
                "x".into(),
                Box::new(domain.clone()),
                Box::new(domain.clone()),
            );
            let id = Lam(3, "x".into(), Box::new(Local(3, "x".into())));
            assert_eq!(
                judgment(out, base, &id, &ty),
                mode != Mode::Evidence || domain == &eq
            );
        }
    }
    for endpoint in [zero.clone(), Nat(1u8.into())] {
        for witness in [c("#proof"), zero.clone()] {
            for value in [zero.clone(), c("#proof")] {
                let v = call(
                    "#subst",
                    [
                        nat.clone(),
                        zero.clone(),
                        endpoint.clone(),
                        c("Type"),
                        Lam(1, "x".into(), Box::new(nat.clone())),
                        witness.clone(),
                        value.clone(),
                    ],
                );
                assert_eq!(
                    judgment(out, base, &v, &nat),
                    endpoint == zero && witness == c("#proof") && value == zero
                );
            }
        }
    }
}

fn judgments(out: &mut String, base: &Checker) {
    for name in ["#history.Hidden", "#history.hide", "#history.bind"] {
        assert!(judgment(
            out,
            base,
            &base.defs[name],
            &base.nf(&base.globals[name].ty)
        ));
    }
    let p = bundled(
        r#"
identity : @{a : Type} -> a -> a
identity = x => x
second : (x : Nat) -> (y : Nat) -> Nat
second = x => y => y
family : (a : Type) -> a -> Prop
family = a => x => x === x
"#,
    )
    .unwrap();
    let mut core = base.prelude_context();
    core.elaborate(&p);
    assert!(core.report.errors.is_empty(), "{:?}", core.report.errors);
    base.kernel().recheck(&core.submission(&p)).unwrap();
    for name in ["identity", "second", "family"] {
        assert!(judgment(
            out,
            base,
            &core.defs[name],
            &core.globals[name].ty
        ));
    }
    let lit = |x: u32| Nat(x.into());
    let var = |i| Local(i, "x".into());
    let lam = |i, b| Lam(i, "x".into(), Box::new(b));
    let id = core.defs["identity"]
        .clone()
        .annotated(core.globals["identity"].ty.clone());
    let eq = |x, y| call("=", [c("Nat"), x, y]);
    // Nested substitutions under an annotation and in a function position.
    // The payload binder must not extend the outside lambda's usage prefix.
    let move_value = |ty, v| {
        call(
            "#subst",
            [
                c("Nat"),
                var(1),
                var(1),
                c("Type"),
                lam(2, ty),
                c("#proof"),
                v,
            ],
        )
    };
    let fun = arrow(c("Nat"), c("Nat"));
    let f = move_value(fun.clone(), lam(3, lit(7)));
    let x = move_value(c("Nat"), lit(4)).annotated(c("Nat"));
    let applied = f.clone().annotated(fun.clone()).app(x);
    let nested = move_value(c("Nat"), move_value(c("Nat"), applied));
    for (body, ty) in [(f, fun), (nested, c("Nat"))] {
        let t = lam(1, body);
        assert!(judgment(out, base, &t, &arrow(c("Nat"), ty)));
        usage(out, &t);
    }
    // Only erased substitution admits proof and large family carriers.
    // In each case the rejected Type motive would otherwise be valid.
    for a in [eq(lit(1), lit(1)), arrow(c("Nat"), c("Type"))] {
        let endpoint = var(1);
        for (sort, result, payload) in [
            ("Prop", eq(lit(0), lit(0)), c("#proof")),
            ("Type", c("Nat"), lit(0)),
        ] {
            let t = lam(
                1,
                call(
                    "#subst",
                    [
                        a.clone(),
                        endpoint.clone(),
                        endpoint.clone(),
                        c(sort),
                        lam(2, result.clone()),
                        c("#proof"),
                        payload,
                    ],
                ),
            );
            assert_eq!(
                judgment(out, base, &t, &arrow(a.clone(), result)),
                sort == "Prop"
            );
        }
    }
    // Consecutive beta steps may share one traversal of an argument
    // spine. Check both projections and reject the opposite answers.
    for (selected, answer) in [(1, 4), (2, 5)] {
        let projection = lam(1, lam(2, var(selected)))
            .annotated(arrow(c("Nat"), arrow(c("Nat"), c("Nat"))))
            .app(lit(4))
            .app(lit(5));
        for candidate in [4, 5] {
            let goal = eq(projection.clone(), lit(candidate));
            assert_eq!(
                judgment(out, base, &c("#proof"), &goal),
                candidate == answer
            );
        }
    }
    // A beta redex under an unused argument need not compute. Formation
    // still rejects a bad annotation on exactly that argument.
    for (arg, valid) in [(lit(5), true), (lit(5).annotated(c("Type")), false)] {
        let unused = lam(3, var(3)).app(arg);
        let result = lam(1, lit(4)).app(unused);
        for answer in [4, 5] {
            let goal = eq(result.clone(), lit(answer));
            assert_eq!(
                judgment(out, base, &c("#proof"), &goal),
                valid && answer == 4
            );
        }
    }
    let beta = lam(1, var(1)).app(lit(4));
    let mut terms = vec![
        c("Prop"),
        c("Type"),
        c("#Kind"),
        c("Nat"),
        c("#proof"),
        lit(4),
        lam(1, var(1)),
        lam(1, lam(2, var(1))),
        lam(1, lam(2, var(2))),
        beta.clone(),
        // Sequential lets, including a discarded ill-typed inner argument.
        lam(1, lam(2, var(2)).app(var(1))).app(lit(4)),
        lam(1, lam(2, var(1)).app(var(1).annotated(c("Type")))).app(lit(4)),
        id.clone().app(c("Nat")).app(lit(4)),
        id.app(c("Nat")).app(c("Nat")),
        lam(1, lit(4)).app(lit(4).annotated(c("Type"))),
    ];
    let mut types = vec![
        c("Prop"),
        c("Type"),
        c("#Kind"),
        c("Nat"),
        arrow(c("Nat"), c("Nat")),
        eq(beta, lit(4)),
        eq(lit(4), lit(5)),
        eq(c("Nat"), c("Nat")),
        core.globals["identity"].ty.clone(),
    ];
    for m in [Mode::Explicit, Mode::Implicit, Mode::Evidence] {
        for a in [c("Type"), c("Nat"), eq(lit(4), lit(4))] {
            types.push(Pi(
                m.clone(),
                1,
                "x".into(),
                Box::new(a),
                Box::new(c("Nat")),
            ));
        }
    }
    terms.extend(types.iter().cloned());
    for t in &terms {
        for ty in &types {
            judgment(out, base, t, ty);
        }
    }
    for s in ["Type", "Prop", "#Kind"] {
        for x in [c("Nat"), c("Prop")] {
            let t = call(
                "#subst",
                [
                    c("Type"),
                    c("Nat"),
                    x,
                    c(s),
                    lam(1, var(1)),
                    c("#proof"),
                    lit(3),
                ],
            );
            judgment(out, base, &t, &c("Nat"));
        }
    }
    // A free slot 2 in the replacement collides with a binder in the body.
    for b in [
        lam(2, var(1)),
        lam(2, var(1).app(var(2))),
        Pi(
            Mode::Explicit,
            2,
            "x".into(),
            Box::new(var(1)),
            Box::new(eq(var(2), var(1))),
        ),
    ] {
        for v in [var(2), lam(3, var(2)), lit(4)] {
            let got = base.subst(&b, 1, &v);
            writeln!(
                out,
                "subst\t{}\t{}\t{}",
                encode(&b, &[2, 1]),
                encode(&v, &[2]),
                encode(&got, &[2])
            )
            .unwrap();
        }
    }
}

// Compare the actual generated telescope, including corrupt but well-scoped
// alternatives. Abstract Tree as a rigid type variable, distinct from Nat.
fn families(out: &mut String, base: &Checker) {
    let program =
        bundled("Tree ::= { Leaf : Nat -> Tree; Fork : Tree -> Nat -> Tree -> Tree; }").unwrap();
    let mut core = base.prelude_context();
    core.elaborate(&program);
    assert!(core.report.errors.is_empty());
    let carrier = core.id();
    fn abstract_tree(t: &Term, id: Id) -> Term {
        if t == &c("Tree") {
            Local(id, "Tree".into())
        } else {
            t.map_children(|x| abstract_tree(x, id))
        }
    }
    for kind in [Elimination::Family, Elimination::FamilyTable] {
        let table = kind == Elimination::FamilyTable;
        let name = kind.name("Tree");
        let original = core.globals[&name].ty.clone();
        let mut variants = vec![original.clone()];
        // Change one binder at a time, including both appended hypotheses.
        for slot in 0..5 {
            let mut ty = original.clone();
            let Pi(_, _, _, _, rest) = &mut ty else {
                panic!()
            };
            let Pi(_, _, _, fork, _) = &mut **rest else {
                panic!()
            };
            let mut tail = fork;
            for _ in 0..slot {
                let Pi(_, _, _, _, next) = &mut **tail else {
                    panic!()
                };
                tail = next;
            }
            let Pi(_, _, _, domain, _) = &mut **tail else {
                panic!()
            };
            **domain = c("Prop");
            variants.push(ty);
        }
        let mut wrong = original.clone();
        let mut end = &mut wrong;
        for _ in 0..3 {
            let Pi(_, _, _, _, tail) = end else { panic!() };
            end = tail;
        }
        *end = c("Nat");
        variants.push(wrong);
        for (i, ty) in variants.into_iter().enumerate() {
            core.globals.get_mut(&name).unwrap().ty = ty.clone();
            let ok = base.kernel().recheck(&core.submission(&program)).is_ok();
            assert_eq!(ok, i == 0);
            writeln!(
                out,
                "family\t{table}\t{ok}\t{}",
                encode(&abstract_tree(&ty, carrier), &[carrier])
            )
            .unwrap();
        }
        core.globals.get_mut(&name).unwrap().ty = original;
    }
}

fn indexed_families(out: &mut String, base: &Checker) {
    let program =
        bundled("D : Nat -> Type\nD ::= { Z : D 0; S : @{n : Nat} -> D n -> D (n + 1); }").unwrap();
    let mut core = base.prelude_context();
    core.elaborate(&program);
    assert!(core.report.errors.is_empty());
    let carrier = core.id();
    fn abstract_d(t: &Term, id: Id) -> Term {
        if t == &c("D") {
            Local(id, "D".into())
        } else {
            t.map_children(|x| abstract_d(x, id))
        }
    }
    for kind in [Elimination::Family, Elimination::FamilyTable] {
        let table = kind == Elimination::FamilyTable;
        let name = kind.name("D");
        let original = core.globals[&name].ty.clone();
        for mutation in 0..=5 {
            let mut ty = original.clone();
            let Pi(_, _, _, _, rest) = &mut ty else {
                panic!()
            };
            let Pi(_, _, _, handler, tail) = &mut **rest else {
                panic!()
            };
            let Pi(m, _, _, _, step) = &mut **handler else {
                panic!()
            };
            let Pi(_, _, _, child, ih) = &mut **step else {
                panic!()
            };
            let Pi(_, _, _, hyp, _) = &mut **ih else {
                panic!()
            };
            let Pi(mode, _, _, _, scrutinee) = &mut **tail else {
                panic!()
            };
            let Pi(_, _, _, domain, _) = &mut **scrutinee else {
                panic!()
            };
            match mutation {
                0 => (),
                1 => *m = Mode::Explicit,
                2 => **child = call("D", [Nat(0u8.into())]),
                3 => **hyp = c("Nat"),
                4 => *mode = Mode::Explicit,
                _ => **domain = call("D", [Nat(0u8.into())]),
            }
            core.globals.get_mut(&name).unwrap().ty = ty.clone();
            let ok = base.kernel().recheck(&core.submission(&program)).is_ok();
            assert_eq!(ok, mutation == 0);
            writeln!(
                out,
                "indexed\t{table}\t{ok}\t{}",
                encode(&abstract_d(&ty, carrier), &[carrier])
            )
            .unwrap();
        }
        core.globals.get_mut(&name).unwrap().ty = original;
    }
}

// Read every slot of the actual lowered recurrence, not only the empty
// path exposed by the source definition. Abstract Bool and List as globals
// in the external telescope of the logical fragment.
fn selectors(out: &mut String, base: &Checker) {
    let p = bundled(include_str!("../../../../tests/families.nk")).unwrap();
    let env = base.checked_library(&p).unwrap();
    assert!(env.defs["Indexed"].references_global("#history.push"));
    assert!(env.defs["#history.push"].references_global("#family.Nat"));
    let boolean = env.id();
    let list = env.id();
    fn project(t: &Term, boolean: Id, list: Id) -> Term {
        match t {
            Const(n) if n == "List" => Local(list, n.clone()),
            Const(n) if n == "Bool" => Local(boolean, n.clone()),
            _ => t.map_children(|x| project(x, boolean, list)),
        }
    }
    let mut value = c("Z");
    for n in 0..=10u8 {
        let size = Nat(n.into());
        let mut term = env.expose_alias(&call("Indexed", [size.clone(), value.clone()]));
        assert_eq!(term.named().0, "#familyTable.D");
        let App(_, args) = &mut term else { panic!() };
        assert_eq!(args.pop(), Some(Nat(0u8.into())));
        for slot in [0u8, 1, 2, 99] {
            let query = term.clone().app(Nat(slot.into()));
            let got = env.nf(&query);
            assert!(
                !got.references_global("#history.push"),
                "stuck at {n},{slot}"
            );
            let output = encode(&project(&got, boolean, list), &[boolean, list]);
            writeln!(out, "selector\t{n}\t{slot}\t{output}").unwrap();
        }
        value = call("S", [size, value]);
    }
}

// Keep the arithmetic expression neutral in Lean: abstract n-n as i and
// subtractSelf n as h : i = 0. Expand the checked transport and symmetry
// bodies, never replace a law with definitional equality.
fn dependent_transport(out: &mut String, base: &Checker) {
    fn project(base: &Checker, t: &Term, law: Option<(Id, Id)>) -> Term {
        match t.named() {
            ("-", [x, y])
                if x == y
                    && let Some((i, _)) = law =>
            {
                Local(i, "i".into())
            }
            ("#law.subtractSelf", [_]) if let Some((_, h)) = law => Local(h, "h".into()),
            ("sym", args) => {
                let body = args
                    .iter()
                    .cloned()
                    .fold(base.hints.equality_bodies["sym"].clone(), Term::app);
                project(base, &base.expose_alias(&body), law)
            }
            (name, _) if base.erased_prefixes.contains_key(name) => {
                project(base, &base.expose_alias(t), law)
            }
            _ => t.map_children(|x| project(base, x, law)),
        }
    }
    // Lean checks the complete bodies, including symmetry in the inverse
    // wrappers, then erases each one independently of the proposed layout.
    for (name, &prefix) in &base.erased_prefixes {
        let body = project(base, &base.defs[name], None);
        assert!(judgment(out, base, &body, &base.globals[name].ty));
        usage(out, &body);
        let term = encode(&body, &[]);
        for count in prefix.saturating_sub(1)..=prefix + 1 {
            writeln!(out, "payload\t{count}\t{}\t{term}", count == prefix).unwrap();
        }
    }
    for forward in [true, false] {
        let mut k = base.kernel();
        let (i, n) = k.bind("n", &c("Nat"));
        let (p, family) = k.bind("P", &arrow(c("Nat"), c("Type")));
        let h = k.environment().id();
        let expr = family.clone().app(call("-", [n.clone(), n]));
        let zero = family.app(Nat(0u8.into()));
        let (from, to) = if forward { (expr, zero) } else { (zero, expr) };
        let (v, x) = k.bind("x", &from);
        let search = base.prelude_context();
        search.fresh.set(v);
        let term = search.transport_laws(&x, &from, &to).unwrap();
        k.reserve(highest(&term)).unwrap();
        for mutation in [None, Some(4), Some(5)] {
            let mut body = term.clone();
            if let Some(index) = mutation {
                let App(_, args) = &mut body else { panic!() };
                args[index] = c("#proof");
            }
            let ok = k.check(&body, &to).is_ok();
            assert_eq!(ok, mutation.is_none());
            writeln!(
                out,
                "dependent\t{forward}\t{ok}\t{}",
                encode(&project(base, &body, Some((i, h))), &[i, p, h, v])
            )
            .unwrap();
        }
    }
}

fn equality_proofs(out: &mut String, base: &Checker) {
    let mut k = base.kernel();
    let (_, x) = k.bind("x", &c("Nat"));
    let zero = Nat(0u8.into());
    let eq = |x, y| call("=", [c("Nat"), x, y]);
    let (_, h) = k.bind("p", &eq(x.clone(), zero.clone()));
    let mut subst = |left| {
        let id = k.environment().id();
        let v = Local(id, String::new());
        let body = if left {
            eq(v, x.clone())
        } else {
            eq(x.clone(), v)
        };
        call(
            "#subst",
            [
                c("Nat"),
                x.clone(),
                zero.clone(),
                c("Prop"),
                Lam(id, String::new(), Box::new(body)),
                h.clone(),
                c("#proof"),
            ],
        )
    };
    for (name, p) in [
        ("local", h.clone()),
        ("bad", x.clone()),
        ("refl", c("#proof")),
        ("left", subst(true)),
        ("right", subst(false)),
    ] {
        for a in [&x, &zero] {
            for b in [&x, &zero] {
                let goal = eq(a.clone(), b.clone());
                let ok = k.check(&p, &goal).is_ok();
                let Local(i, _) = x else { unreachable!() };
                writeln!(out, "cert\t{ok}\t{name}\t{}", encode(&goal, &[i, 0])).unwrap();
            }
        }
    }
}

// Exercise the surface operations and actual replayed GADT reductions. Lean
// sees the original schedules and the final cells, not an intermediate map.
fn products(out: &mut String, base: &Checker) {
    let inputs = ["", "a:1", "b:2", "a:3,b:4"];
    let mut src = String::new();
    let mut cases = vec![];
    for (i, row) in inputs.iter().enumerate() {
        writeln!(src, "row{i} = {{ {} }}", row.replace(':', " = ")).unwrap();
    }
    let mut add = |case: String, expression: String| {
        let name = format!("result{}", cases.len());
        writeln!(src, "{name} = {expression}").unwrap();
        cases.push((case, c(&name)));
    };
    for (i, left) in inputs.iter().enumerate() {
        // There is no dynamic missing-field projection. Generate a closed
        // projection only when its label is present in the source fixture.
        let copy = |from: char, to: char| {
            if left.contains(from) {
                format!("{{ {to} = row{i}.{from} }}")
            } else {
                "{}".into()
            }
        };
        for from in 'a'..='c' {
            for to in 'a'..='c' {
                add(format!("copy\t{left}\t{from}\t{to}"), copy(from, to));
            }
        }
        for (j, right) in inputs.iter().enumerate() {
            add(
                format!("overlay\t{left}\t{right}"),
                format!("overlay row{i} row{j}"),
            );
            for (src, dst) in [
                ("ab", "ba"),
                ("ab", "cc"),
                ("ac", "bb"),
                ("aba", "cc"),
                ("b", "ab"),
                ("", "a"),
            ] {
                let mut result = format!("row{j}");
                for (from, to) in src.chars().zip(dst.chars()) {
                    result = format!("overlay ({result}) {}", copy(from, to));
                }
                add(format!("transfer\t{right}\t{left}\t{src}\t{dst}"), result);
            }
        }
    }
    // First stop both projections on an unknown outer record. After
    // substituting the constructor, compare the resumed computations
    // with Lean's copies of the original inner fields.
    src.push_str(
        "nested = { inner = row3 }\n\
         selectA : { inner : { a : Nat, b : Nat } } -> { c : Nat }\n\
         selectA = r => { c = r.inner.a }\n\
         selectB : { inner : { a : Nat, b : Nat } } -> { c : Nat }\n\
         selectB = r => { c = r.inner.b }\n",
    );
    let checked = base.checked_library(&bundled(&src).unwrap()).unwrap();
    let env = checked.kernel().into_environment();
    let id = env.id();
    let open = |name| env.nf(&c(name).app(Local(id, "r".into())));
    let (a, b) = (open("selectA"), open("selectB"));
    assert!(a.free(id) && b.free(id) && !env.defeq(&a, &b));
    for (key, term) in [("a", a), ("b", b)] {
        let resumed = env.subst(&term, id, &c("nested"));
        cases.push((format!("copy\t{}\t{key}\tc", inputs[3]), resumed));
    }
    for (case, term) in cases {
        let value = env.nf(&term);
        let ("#product.Wrap", [List(keys), _, payload]) = value.named() else {
            panic!("{case}: {value}")
        };
        let mut cells = payload;
        let mut fields = vec![];
        for key in keys {
            let ("#product.Cons", [label @ Text(k), _, _, Nat(n), tail]) = cells.named() else {
                panic!("{case}: {cells}")
            };
            assert_eq!(label, key);
            fields.push(format!("{k}:{n}"));
            cells = tail;
        }
        assert_eq!(*cells, c("#product.Nil"));
        writeln!(out, "{case}\t{}", fields.join(",")).unwrap();
    }
}

fn coverage(out: &mut String, base: &Checker) {
    let pat = |name: &str, args| Pattern {
        name: name.into(),
        span: 0..0,
        fields: vec![],
        rest: None,
        constructor: name != "_",
        args,
    };
    let wild = pat("_", vec![]);
    let patterns = [
        pat(compact::ZERO, vec![]),
        pat(compact::SUCC, vec![wild.clone()]),
        wild,
    ];
    for mask in 0..8 {
        let mut arms = vec![];
        let mut tags = String::new();
        for (i, p) in patterns.iter().enumerate() {
            if mask & (1 << i) != 0 {
                arms.push((p.clone(), c("Nat")));
                tags.push(['0', '1', '_'][i]);
            }
        }
        let result = base.covered(&c("Nat"), &arms);
        writeln!(out, "covered\t{result}\t{tags}").unwrap();
    }
}

// Compare the actual table of checked conclusions, independently of
// literal computation. Include overlapping patterns and unmatched inputs.
fn symbolic(out: &mut String, base: &Checker) {
    let atoms = [
        Nat(0u8.into()),
        Nat(1u8.into()),
        Nat(2u8.into()),
        Local(base.id(), "x".into()),
        Local(base.id(), "y".into()),
    ];
    for op in ["+", "-", "*"] {
        for (i, x) in atoms.iter().enumerate() {
            for (j, y) in atoms.iter().enumerate() {
                let result = base.rewrite(op, &[x.clone(), y.clone()]);
                let result = result.map_or_else(
                    || "none".into(),
                    |v| atoms.iter().position(|a| *a == v).unwrap().to_string(),
                );
                writeln!(out, "law\t{op}\t{i}\t{j}\t{result}").unwrap();
            }
        }
    }
}

// Compare exactly one step, before normalizing recursive calls. Encode a
// successor and the equivalent compact offset with the same spelling.
fn constructor_steps(out: &mut String, base: &Checker) {
    fn render(t: &Term) -> String {
        match t {
            Local(i, _) => format!("v{i}"),
            Nat(n) => n.to_string(),
            _ => match t.named() {
                (compact::SUCC, [x]) => format!("(+ {} 1)", render(x)),
                (op @ ("+" | "-" | "*"), [x, y]) => format!("({op} {} {})", render(x), render(y)),
                _ => panic!("not arithmetic: {t}"),
            },
        }
    }
    let env = base.kernel().into_environment();
    let x = Local(1, "x".into());
    let y = Local(2, "y".into());
    let product = call("*", [y.clone(), x.clone()]);
    let inputs = [
        Nat(0u8.into()),
        x.clone(),
        y.clone(),
        product.clone(),
        c(compact::SUCC).app(x.clone()),
        call("+", [x, Nat(1u8.into())]),
        c(compact::SUCC).app(y),
        call("+", [product, Nat(1u8.into())]),
    ];
    for op in ["+", "-", "*"] {
        for (i, a) in inputs.iter().enumerate() {
            for (j, b) in inputs.iter().enumerate() {
                let step = env.integer(op).unwrap().constructor_step(&env, a, b);
                let result = step.as_ref().map_or_else(|| "none".into(), render);
                writeln!(out, "step\t{op}\t{i}\t{j}\t{result}").unwrap();
            }
        }
    }
}

// The same checker with all four combinations of optional shortcuts. Check
// the proof, not just the normal form: a stale value must not admit Refl.
fn conversion(out: &mut String, base: &Checker) {
    let lit = |n: u32| Nat(n.into());
    for x in 0..=3 {
        for y in 0..=3 {
            let sum = call("+", [lit(x), lit(y)]);
            let against = |v| {
                call(
                    "#cmp.list",
                    [
                        c("Nat"),
                        c("#cmp.nat"),
                        List(vec![sum.clone()]),
                        List(vec![lit(v)]),
                    ],
                )
            };
            for v in [x + y, x + y + 1] {
                let value = call(
                    "recBool",
                    [
                        Lam(1, "b".into(), Box::new(c("Nat"))),
                        lit(1),
                        lit(0),
                        against(v),
                    ],
                );
                for answer in [0, 1] {
                    let goal = call("=", [c("Nat"), value.clone(), lit(answer)]);
                    for integers in [true, false] {
                        for lists in [true, false] {
                            let mut k = base.kernel();
                            if !integers {
                                k.environment().steps = None;
                            }
                            if !lists {
                                k.environment().list_operations.clear();
                            }
                            k.classifier(&goal).unwrap();
                            let ok = k.check(&c("#proof"), &goal).is_ok();
                            assert_eq!(
                                ok,
                                (x + y == v) == (answer == 1),
                                "integers={integers} lists={lists}: {goal}"
                            );
                        }
                    }
                    let ok = base.kernel().check(&c("#proof"), &goal).is_ok();
                    writeln!(out, "conversion\t{x}\t{y}\t{v}\t{answer}\t{ok}").unwrap();
                }
            }
        }
    }
}

#[test]
fn optional_shortcuts_preserve_small_mixed_judgments() {
    let mut base = Checker::default();
    base.prelude();
    conversion(&mut String::new(), &base);
}

fn numbers(out: &mut String, base: &Checker) {
    // Also exercise the actual conversion dispatcher and, where unary
    // reduction fits the budget, the checked recursor bodies without it.
    let mut reference = base.kernel().into_environment();
    reference.steps = None;
    let nz = Local(reference.id(), "nz".into());
    // Prefixes, excess arguments and one neutral slot at a time. Only the
    // quotient proof slot can be opaque in a successful literal operation.
    for (name, op) in base.integer_operations() {
        let contract = base.integer(name).unwrap();
        for len in 0..=op.arity() + 1 {
            for hole in 0..=len {
                let args: Vec<_> = (0..len)
                    .map(|i| {
                        if i == hole {
                            nz.clone()
                        } else {
                            Nat((7 - i).into())
                        }
                    })
                    .collect();
                let got = contract
                    .literal(&args)
                    .map_or("none".into(), |n| n.to_string());
                writeln!(out, "integer\t{name}\t{len}\t{hole}\t{got}").unwrap();
                if op == compact::Integer::Quotient && len > 0 && len < op.arity() {
                    let partial = call(name, args);
                    assert_eq!(base.nf(&partial), partial);
                }
            }
        }
    }
    let big = (BigUint::from(1u8) << 257usize) + 19u8;
    for x in (0u32..=16).map(BigUint::from).chain([big.clone()]) {
        for n in (0u32..=7).map(BigUint::from).chain([big.clone()]) {
            for op in ["+", "-", "*"] {
                let expr = call(op, [Nat(x.clone()), Nat(n.clone())]);
                let got = base.integer(op).unwrap().literal(expr.named().1).unwrap();
                assert_eq!(base.nf(&expr), Nat(got.clone()));
                if x.bits() <= 3 && n.bits() <= 3 {
                    assert_eq!(reference.nf(&expr), Nat(got.clone()), "{expr}");
                }
                writeln!(out, "arith\t{op}\t{x}\t{n}\t{got}").unwrap();
            }
            for left in (0u32..=9)
                .map(BigUint::from)
                .chain([&big - 1u8, big.clone()])
            {
                let expr = call(
                    compact::QUOTIENT,
                    [
                        Nat(x.clone()),
                        Nat(n.clone()),
                        nz.clone(),
                        Nat(left.clone()),
                    ],
                );
                let got = base
                    .integer(compact::QUOTIENT)
                    .unwrap()
                    .literal(expr.named().1);
                assert_eq!(
                    base.nf(&expr),
                    got.clone().map(Nat).unwrap_or_else(|| expr.clone())
                );
                if x.bits() <= 3
                    && n.bits() <= 3
                    && left.bits() <= 3
                    && let Some(v) = &got
                {
                    assert_eq!(reference.nf(&expr), Nat(v.clone()), "{expr}");
                }
                let got = got.map_or("none".into(), |v| v.to_string());
                writeln!(out, "quot\t{x}\t{n}\t{left}\t{got}").unwrap();
            }
        }
    }
}

// The result at a grandchild is two elements shorter. Compare both the
// permutation and the dependent tail operation against plain Lean lists.
fn vectors(base: &Checker) -> Checker {
    let p = bundled(
        r#"V : Nat -> Type
V ::= { N : V 0; C : @{n : Nat} -> Nat -> V n -> V (n + 1); }
swap : @{n : Nat} -> V n -> V n
swap = \{ N => N; C x N => C x N; C x (C y xs) => C y (C x (swap xs)); }
tail : @{n : Nat} -> V (n + 1) -> V n
tail = \{ C _ xs => xs; }"#,
    )
    .unwrap();
    let env = base.checked_library(&p).unwrap();
    for name in ["swap", "tail"] {
        let body = &env.defs[name];
        assert!(body.references_global("recV") && !body.references_global(name));
        assert!(!body.any(&|t| matches!(t, Case(..))));
    }
    assert!(env.defs["tail"].references_global("transport"));
    env
}

fn vector(out: &mut String, env: &Checker, digits: &[u8], input: &str) {
    fn encode(mut v: &Term, len: usize) -> String {
        let mut text = String::new();
        for i in (0..len).rev() {
            let ("C", [index, Nat(x), xs]) = v.named() else {
                panic!("stuck vector: {v}")
            };
            assert_eq!(index, &Nat(i.into()));
            text.push_str(&x.to_string());
            v = xs;
        }
        assert_eq!(v, &c("N"));
        text
    }
    let mut v = c("N");
    for (i, x) in digits.iter().rev().enumerate() {
        v = call("C", [Nat(i.into()), Nat((*x).into()), v]);
    }
    let len = digits.len();
    let result = env.nf(&call("swap", [Nat(len.into()), v]));
    let swapped = encode(&result, len);
    let tail = if len == 0 {
        String::new()
    } else {
        encode(
            &env.nf(&call("tail", [Nat((len - 1).into()), result])),
            len - 1,
        )
    };
    writeln!(out, "vector\t{input}\t{swapped}\t{tail}").unwrap();
}

// Exercise the generic loop independently of the equality plan installed by
// bootstrap. Include mismatches before and after a neutral element.
fn terminal_tables(out: &mut String) {
    use compact::{ListCall, ListOp};
    for bits in 0u8..16 {
        let plan = compact::PairPlan {
            both_empty: bits & 1 != 0,
            left_empty: bits & 2 != 0,
            right_empty: bits & 4 != 0,
            mismatch: bits & 8 != 0,
        };
        for input in ["", "1", "11", "10", "02", "12", "20"] {
            for count in 0..=3 {
                let xs = List(input.bytes().map(|b| Nat((b - b'0').into())).collect());
                let ys = List(vec![Nat(0u8.into()); count]);
                let mut args = [c("Nat"), c("test"), xs, ys];
                let run = |op: ListOp, args: &[Term]| match op.apply(
                    args,
                    |v| match v {
                        List(items) => Some(items.iter()),
                        _ => None,
                    },
                    |f, x, y| {
                        assert_eq!(f, &c("test"));
                        assert_eq!(y, &Nat(0u8.into()));
                        if x == &Nat(2u8.into()) {
                            Err(())
                        } else {
                            Ok(x == &Nat(1u8.into()))
                        }
                    },
                ) {
                    Ok(ListCall::Value(b)) => Some(b),
                    Err(()) => None,
                    other => panic!("expected a saturated call, got {other:?}"),
                };
                let got = run(ListOp::Pairs(plan), &args);
                let value = got.map_or("none".into(), |b| b.to_string());
                args[1] = c("Nat");
                let lengths = run(ListOp::Lengths(plan), &args[1..]).unwrap();
                writeln!(out, "scan\t{bits}\t{input}\t{count}\t{value}\t{lengths}").unwrap();
            }
        }
    }
}

fn lists(out: &mut String, base: &Checker) {
    let indexed = vectors(base);
    // Exercise actual lowering, not a Rust copy of the history algorithm.
    // Short tails deliberately overlap with the first pattern.
    let program = bundled(
        r"stride : List Nat -> Nat
stride = \{
  ListCons x (ListCons _ (ListCons _ rest)) => x + 10 * stride rest;
  ListCons _ (ListCons y _) => y;
  ListCons x _ => x;
  ListNil => 0;
}",
    )
    .unwrap();
    let compiled = base.checked_library(&program).unwrap();
    let body = &compiled.defs["stride"];
    assert!(body.references_global("recList") && !body.references_global("stride"));
    assert!(!body.any(&|t| matches!(t, Case(..))));
    // Encode the outcome of the comparison at each position as a trit:
    // false / true / stuck. Vary the shorter side and both empty cases.
    let lam = |id, body| Lam(id, String::new(), Box::new(body));
    let always = lam(1, lam(2, c("True")));
    let first = lam(1, lam(2, Local(1, String::new())));
    let unknown = Local(base.id(), "unknown".into());
    let fast = base.kernel().into_environment();
    assert_eq!(fast.list_operations.len(), 2);
    let mut reference = base.kernel().into_environment();
    reference.list_operations.clear();
    let step = lam(
        1,
        lam(
            2,
            call(
                "+",
                [
                    Local(1, String::new()),
                    call("*", [Nat(10u8.into()), Local(2, String::new())]),
                ],
            ),
        ),
    );
    for len in 0..=4 {
        for mut code in 0..3usize.pow(len) {
            let digits: Vec<_> = (0..len)
                .map(|_| {
                    let n = (code % 3) as u8;
                    code /= 3;
                    n
                })
                .collect();
            let input: String = digits.iter().map(|n| char::from(b'0' + n)).collect();
            vector(out, &indexed, &digits, &input);
            let xs = List(digits.iter().map(|n| Nat((*n).into())).collect());
            let Nat(stride) = compiled.nf(&c("stride").app(xs.clone())) else {
                panic!("stuck stride: {input}")
            };
            writeln!(out, "stride\t{input}\t{stride}").unwrap();
            let fold = call(
                "iterList",
                [c("Nat"), c("Nat"), Nat(0u8.into()), step.clone(), xs],
            );
            let Nat(got) = base.nf(&fold) else {
                panic!("stuck fold: {fold}")
            };
            writeln!(out, "fold\t{input}\t{got}").unwrap();
            let left = List(
                digits
                    .iter()
                    .map(|d| match d {
                        0 => c("False"),
                        1 => c("True"),
                        _ => unknown.clone(),
                    })
                    .collect(),
            );
            for count in 0..=5 {
                // Test the named length shortcut separately from a direct
                // worker application with the same constant callback.
                for (mode, name, cmp) in [
                    ("worker", compact::LIST_COMPARE, Some(&first)),
                    ("constant", compact::LIST_COMPARE, Some(&always)),
                    ("length", compact::SAME_LENGTH, None),
                    ("guarded", "#cmp.list", Some(&first)),
                ] {
                    let mut args = vec![c("Bool")];
                    args.extend(cmp.cloned());
                    args.extend([left.clone(), List(vec![c("False"); count])]);
                    let test = call(name, args.clone());
                    let got = fast.nf(&test);
                    let ordinary = reference.nf(&test);
                    let result = match ordinary.named() {
                        ("True", []) | ("False", []) => {
                            assert_eq!(got, ordinary, "{test}");
                            if got == c("True") { "true" } else { "false" }
                        }
                        // Ordinary elimination exposes the stuck head test;
                        // the compact path retains the whole worker call.
                        ("recBool", [_, _, _, test]) if test == &unknown => {
                            assert_eq!(got, call(compact::LIST_COMPARE, args));
                            "none"
                        }
                        _ => panic!("unexpected reduction: {test} => {ordinary}"),
                    };
                    writeln!(out, "pairs\t{mode}\t{input}\t{count}\t{result}").unwrap();
                }
            }
        }
    }
}

#[test]
#[ignore = "run through cargo xtask crosscheck with the pinned Lean toolchain"]
fn emit_formal_cases() {
    let mut base = Checker::default();
    base.prelude();
    let mut out = String::new();
    standalone(&mut out);
    sealed(&mut out, &base);
    batches(&mut out, &base);
    boundary(&mut out, &base);
    judgments(&mut out, &base);
    handlers(&mut out);
    host_layouts(&mut out, &base);
    families(&mut out, &base);
    indexed_families(&mut out, &base);
    selectors(&mut out, &base);
    dependent_transport(&mut out, &base);
    equality_proofs(&mut out, &base);
    symbolic(&mut out, &base);
    constructor_steps(&mut out, &base);
    conversion(&mut out, &base);
    numbers(&mut out, &base);
    terminal_tables(&mut out);
    lists(&mut out, &base);
    products(&mut out, &base);
    coverage(&mut out, &base);
    std::fs::write(std::env::var_os("NAKTAM_FORMAL_CASES").unwrap(), out).unwrap();
}
