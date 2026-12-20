//! Bootstrap-only computation and erasure contracts. The fixed equations are trusted
//! specifications of compact operations, never user-supplied rewrite rules.
use super::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::compact::{CONS, LIST_COMPARE, NIL, SAME_LENGTH};
use naktam_elab::resolve::Resolver;

pub(super) const PAIRS: &str = include_str!("pairs-steps.nk");

// Erase only annotations and saturated substitutions, never beta-reduce
// away a computation that full evaluation would force. Count the actual
// binders, not the arrows of a possibly function-valued payload.
fn erased_prefix(mut body: &Term) -> Option<usize> {
    let mut binders = vec![];
    loop {
        match body {
            Ann(t, _) => body = t,
            Lam(i, _, rest) => {
                binders.push(*i);
                body = rest;
            }
            _ => break,
        }
    }
    let (last, prefix) = binders.split_last()?;
    let mut payload = body.substitution_payload()?;
    loop {
        match payload {
            Ann(t, _) => payload = t,
            Local(i, _) if i == last => break,
            _ => payload = payload.substitution_payload()?,
        }
    }
    // Each skipped parameter must actually occur in the erased operands.
    prefix.iter().all(|i| body.free(*i)).then_some(prefix.len())
}

impl Checker {
    pub(super) fn equality_library(&self, program: &Program) -> Checked<Self> {
        let mut checked = self.checked_library(program)?;
        // Inspect only definitions added by this replay. Publish the batch
        // atomically: falling back to eager calls could evaluate an index.
        let state = &mut checked.state;
        for name in &state.order[self.order.len()..] {
            let count = erased_prefix(&state.defs[name])
                .with_context(|| format!("invalid equality wrapper `{name}`"))?;
            state.erased_prefixes.insert(name.clone(), count);
        }
        Ok(checked)
    }

    // Even a proved propositional equality cannot authorize reduction.
    pub(super) fn computation<'a>(
        &self,
        name: &str,
        goal: &'a Term,
        result: &str,
    ) -> Checked<(&'a Term, &'a Term)> {
        let ("=", [carrier, lhs, rhs]) = goal.named() else {
            bail!("not an equation: {name}")
        };
        ensure!(
            *carrier == c(result) && lhs != rhs && self.defeq(lhs, rhs),
            "invalid equation: {name}"
        );
        Ok((lhs, rhs))
    }

    pub(super) fn check_pairs(&self, source: &str) -> Checked<()> {
        ensure!(!self.compact_pairs, "list comparison already enabled");
        let mut file = naktam_syntax::parse(source)?;
        let names = BTreeMap::from([
            ("pairs".into(), LIST_COMPARE.into()),
            ("sameLength".into(), SAME_LENGTH.into()),
        ]);
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        let checked = self.checked_library(&naktam_elab::elaborate(&file, vec![])?)?;
        let mut cases = BTreeSet::new();
        let mut length = false;
        for (name, ty) in &checked.signatures {
            let (params, goal) = inductive::peel(ty.clone());
            let (lhs, rhs) = checked.computation(name, &goal, "Bool")?;
            if let (SAME_LENGTH, [a @ Local(_, _), xs @ Local(i, _), ys @ Local(j, _)]) =
                lhs.named()
            {
                let (LIST_COMPARE, [b, test, l, r]) = rhs.named() else {
                    bail!("not a worker specialization: {name}")
                };
                // A length test must compute True on two arbitrary elements.
                // Inspect neither the callback's syntax nor a sample value.
                let element = || Local(checked.id(), String::new());
                ensure!(
                    !length
                        && i != j
                        && params.len() == 3
                        && (a, xs, ys) == (b, l, r)
                        && checked.defeq(&test.clone().app(element()).app(element()), &c("True")),
                    "invalid length specialization: {name}"
                );
                length = true;
                continue;
            }
            let (LIST_COMPARE, [a @ Local(i, _), Local(j, _), left, right]) = lhs.named() else {
                bail!("invalid worker equation: {name}")
            };
            // Require all four constructor pairs, with independent, rigid
            // arguments. Do not inspect the worker's compiled recursors.
            let mut vars = BTreeSet::from([*i, *j]);
            let mut cons = |t: &Term| match t.named() {
                (NIL, [b]) if b == a => Ok(false),
                (CONS, [b, Local(x, _), Local(xs, _)])
                    if b == a && vars.insert(*x) && vars.insert(*xs) =>
                {
                    Ok(true)
                }
                _ => bail!("invalid list input: {t}"),
            };
            ensure!(
                cases.insert((cons(left)?, cons(right)?)) && vars.len() == params.len(),
                "invalid case: {name}"
            );
        }
        ensure!(length && cases.len() == 4, "missing list equations");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equality_layouts_require_replayed_projections_and_publish_together() {
        let mut base = Checker::default();
        base.prelude();
        let wrapper = r#"forward : {x : Nat} -> {y : Nat} -> (x === y) -> (Nat -> Nat) -> Nat -> Nat
forward = xy => f => subst xy ((k : Nat) => Nat -> Nat) (subst xy ((k : Nat) => Nat -> Nat) f)"#;
        let program = foundation(wrapper, None).unwrap();
        let checked = base.equality_library(&program).unwrap();
        assert_eq!(checked.erased_prefixes["forward"], 3);
        // The identical body in an ordinary library grants no layout.
        let ordinary = base.checked_library(&program).unwrap();
        assert_eq!(ordinary.erased_prefixes, base.erased_prefixes);
        for bad in [
            "bad : Nat -> Nat\nbad = x => x",
            "bad : {x : Nat} -> {y : Nat} -> (x === y) -> Nat -> Nat\nbad = h => n => subst h ((k : Nat) => Nat) x",
            "bad : {x : Nat} -> {y : Nat} -> (x === y) -> Nat -> Nat\nbad = h => n => subst h ((k : Nat) => Nat) (n + 0)",
            "bad : {x : Nat} -> {y : Nat} -> (x === y) -> Nat -> Nat -> Nat\nbad = h => extra => n => subst h ((k : Nat) => Nat) n",
        ] {
            let program = foundation(&format!("{wrapper}\n{bad}"), None).unwrap();
            let err = base
                .equality_library(&program)
                .err()
                .expect("invalid wrapper");
            assert!(
                err.to_string().contains("invalid equality wrapper `bad`"),
                "{err:#}"
            );
            assert!(!base.erased_prefixes.contains_key("forward"));
            assert!(!base.globals.contains_key("forward"));
        }
    }

    #[test]
    fn list_contract_requires_all_four_independent_cases_without_the_shortcut() {
        let mut env = Checker::default();
        env.prelude();
        assert!(env.compact_pairs);
        assert!(env.check_pairs(PAIRS).is_err());
        assert!(!env.globals.contains_key("bothCons"));
        assert!(!env.globals.contains_key("lengthPass"));
        env.compact_pairs = false;
        env.check_pairs(PAIRS).unwrap();
        for source in [
            PAIRS.split_once("lengthPass :").unwrap().0.to_owned(),
            PAIRS.replace(
                "xs ys === pairs (x => y => True) xs ys",
                "xs xs === pairs (x => y => True) xs xs",
            ),
            PAIRS.replace("ListNil (ListCons y ys)", "(ListCons y ys) ListNil"),
            PAIRS
                .replace("ListCons y ys)\n", "ListCons x ys)\n")
                .replace("eq x y", "eq x x"),
        ] {
            assert!(env.check_pairs(&source).is_err(), "{source}");
        }
    }

    #[test]
    fn comparison_depends_on_computation_not_the_shape_of_the_body() {
        // Replay each alternate implementation before testing its equations.
        let mut base = Checker::default();
        base.prelude();
        base.compact_pairs = false;
        for name in [LIST_COMPARE, SAME_LENGTH] {
            base.defs.remove(name);
            base.globals.remove(name);
            base.order.retain(|n| n != name);
        }
        let worker = |from, to| {
            let source = include_str!("compare.nk").replace(from, to);
            let file = comparison_file(&source).unwrap();
            let mut program = naktam_elab::elaborate(&file, vec![]).unwrap();
            program.items.retain(|item| {
                matches!(
                    &item.kind,
                    ItemKind::Signature(n, _) | ItemKind::Def(n, _) if naktam_core::compact::list_operation(n)
                )
            });
            base.checked_library(&program).unwrap()
        };
        worker("ListNil => True", "ListNil => not False")
            .check_pairs(PAIRS)
            .unwrap();
        let callback = "x => y => True";
        worker(callback, "x => y => not False")
            .check_pairs(PAIRS)
            .unwrap();
        let wrong = worker(callback, "x => y => False");
        assert!(wrong.check_pairs(PAIRS).is_err());
        // Even a matching but corrupted specification cannot grant this shortcut.
        let err = wrong
            .check_pairs(&PAIRS.replace(callback, "x => y => False"))
            .unwrap_err();
        assert!(
            err.to_string().contains("invalid length specialization"),
            "{err:#}"
        );
        let one = List(vec![c("True")]);
        assert_eq!(
            wrong.nf(&call(SAME_LENGTH, [c("Bool"), one.clone(), one])),
            c("False")
        );
        for (from, to) in [
            ("ListNil => True", "ListNil => False"),
            ("ListCons y ys => False", "ListCons y ys => True"),
            ("ListNil => False", "ListNil => True"),
            ("eq x y", "eq y x"),
            ("pairs eq xs ys", "True"),
        ] {
            let env = worker(from, to);
            assert!(env.check_pairs(PAIRS).is_err(), "{to}");
            if from == "ListNil => True" {
                // Both the wrapper and worker must use ordinary elimination.
                for name in [LIST_COMPARE, "#cmp.list"] {
                    let empty = call(name, [c("Nat"), c("#cmp.nat"), List(vec![]), List(vec![])]);
                    assert_eq!(env.nf(&empty), c("False"));
                }
            }
        }
    }
}
