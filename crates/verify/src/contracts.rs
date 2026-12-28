//! Bootstrap-only computation and erasure contracts. The fixed equations are trusted
//! specifications of compact operations, never user-supplied rewrite rules.
use super::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::compact::{CONS, NIL, PairPlan};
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
            let count = erased_prefix(Bodies::new(state).require(name))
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

    // Compile a single private worker and its always-continue specialization.
    // Names identify the checked definitions, not their behavior.
    pub(super) fn check_pairs(&self, source: &str) -> Checked<BTreeMap<String, ListOp>> {
        ensure!(
            self.list_operations.is_empty(),
            "list comparison already enabled"
        );
        let mut file = naktam_syntax::parse(source)?;
        let names = self
            .defs
            .keys()
            .filter_map(|n| Some((n.strip_prefix("#cmp.")?.to_owned(), n.clone())))
            .collect();
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        let checked = self.checked_library(&naktam_elab::elaborate(&file, vec![])?)?;
        let mut cases = BTreeMap::new();
        let mut workers = BTreeSet::new();
        let mut length = None;
        for (name, ty) in &checked.signatures {
            let (params, goal) = inductive::peel(ty.clone());
            let (lhs, rhs) = checked.computation(name, &goal, "Bool")?;
            let (target, args) = lhs.named();
            ensure!(
                target.starts_with("#cmp.") && Bodies::new(self).contains(target),
                "not a checked comparison: {name}"
            );
            if let [a @ Local(_, _), xs @ Local(i, _), ys @ Local(j, _)] = args {
                let (worker, [b, test, l, r]) = rhs.named() else {
                    bail!("not a worker specialization: {name}")
                };
                let element = || Local(checked.id(), String::new());
                ensure!(
                    length.is_none()
                        && i != j
                        && params.len() == 3
                        && (a, xs, ys) == (b, l, r)
                        && checked.defeq(&test.clone().app(element()).app(element()), &c("True")),
                    "invalid length specialization: {name}"
                );
                length = Some(target.to_owned());
                workers.insert(worker.to_owned());
                continue;
            }
            let [a @ Local(i, _), cmp @ Local(j, _), left, right] = args else {
                bail!("invalid worker equation: {name}")
            };
            workers.insert(target.to_owned());
            let mut vars = BTreeSet::from([*i, *j]);
            let mut cons = |t: &Term| match t.named() {
                (NIL, [b]) if b == a => Ok(None),
                (CONS, [b, x @ Local(k, _), xs @ Local(l, _)])
                    if b == a && vars.insert(*k) && vars.insert(*l) =>
                {
                    Ok(Some((x.clone(), xs.clone())))
                }
                _ => bail!("invalid list input: {t}"),
            };
            let (left, right) = (cons(left)?, cons(right)?);
            let key = (left.is_some(), right.is_some());
            ensure!(
                vars.len() == params.len() && !cases.contains_key(&key),
                "invalid case: {name}"
            );
            // Inspect the equation, never the worker's lowering. On two cons
            // cells a neutral head test must guard recursion on both tails.
            let result = checked.nf(rhs);
            let stop = if let (Some((x, xs)), Some((y, ys))) = (left, right) {
                let ("recBool", [_, next, stop, test]) = result.named() else {
                    bail!("missing head test: {name}: {result}")
                };
                ensure!(
                    checked.defeq(test, &cmp.clone().app(x).app(y))
                        && checked.defeq(next, &call(target, [a.clone(), cmp.clone(), xs, ys])),
                    "invalid head or tail order: {name}"
                );
                stop
            } else {
                &result
            };
            let value = match stop.named() {
                ("True", []) => true,
                ("False", []) => false,
                _ => bail!("not a constant terminal case: {name}"),
            };
            cases.insert(key, value);
        }
        let length = length.context("missing length specialization")?;
        ensure!(
            workers.len() == 1 && !workers.contains(&length) && cases.len() == 4,
            "missing or mixed list equations"
        );
        let plan = PairPlan {
            both_empty: cases[&(false, false)],
            left_empty: cases[&(false, true)],
            right_empty: cases[&(true, false)],
            mismatch: cases[&(true, true)],
        };
        Ok(BTreeMap::from([
            (workers.pop_first().unwrap(), ListOp::Pairs(plan)),
            (length, ListOp::Lengths(plan)),
        ]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use naktam_core::compact::{LIST_COMPARE, SAME_LENGTH};

    #[test]
    fn equality_layouts_require_replayed_projections_and_publish_together() {
        let mut base = Checker::default();
        base.prelude();
        let wrapper = r#"forward : @{x : Nat} -> @{y : Nat} -> (x === y) -> (Nat -> Nat) -> Nat -> Nat
forward = xy => f => subst xy ((k : Nat) => Nat -> Nat) (subst xy ((k : Nat) => Nat -> Nat) f)"#;
        let program = foundation(wrapper, None).unwrap();
        let checked = base.equality_library(&program).unwrap();
        assert_eq!(checked.erased_prefixes["forward"], 3);
        // The identical body in an ordinary library grants no layout.
        let ordinary = base.checked_library(&program).unwrap();
        assert_eq!(ordinary.erased_prefixes, base.erased_prefixes);
        for bad in [
            "bad : Nat -> Nat\nbad = x => x",
            "bad : @{x : Nat} -> @{y : Nat} -> (x === y) -> Nat -> Nat\nbad = h => n => subst h ((k : Nat) => Nat) x",
            "bad : @{x : Nat} -> @{y : Nat} -> (x === y) -> Nat -> Nat\nbad = h => n => subst h ((k : Nat) => Nat) (n + 0)",
            "bad : @{x : Nat} -> @{y : Nat} -> (x === y) -> Nat -> Nat -> Nat\nbad = h => extra => n => subst h ((k : Nat) => Nat) n",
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
        assert_eq!(env.list_operations.len(), 2);
        assert!(env.check_pairs(PAIRS).is_err());
        assert!(!env.globals.contains_key("bothCons"));
        assert!(!env.globals.contains_key("lengthPass"));
        env.list_operations.clear();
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
    fn renamed_workers_compile_their_own_end_cases_and_mismatch() {
        let mut base = Checker::default();
        base.prelude();
        base.list_operations.clear();
        // A separate worker accepts a shorter left input, and returns True
        // at a failed test. Its specialization is therefore not equality.
        let rename = |s: &str| s.replace("pairs", "scan").replace("sameLength", "fits");
        let source = include_str!("compare.nk");
        let worker = &source[source.find("pairs :").unwrap()..];
        let worker = rename(worker)
            .replace("ListCons y ys => False", "ListCons y ys => True")
            .replace("False => False", "False => True");
        let spec = rename(PAIRS)
            .replace("(ListCons y ys) === False", "(ListCons y ys) === True")
            .replace("False => False", "False => True");
        let file = comparison_file(&worker).unwrap();
        let ordinary = base
            .checked_library(&naktam_elab::elaborate(&file, vec![]).unwrap())
            .unwrap();
        let mut fast = ordinary.prelude_context();
        fast.list_operations = ordinary.check_pairs(&spec).unwrap();
        assert!(!fast.list_operations.contains_key(LIST_COMPARE));
        assert!(!fast.list_operations.contains_key(SAME_LENGTH));
        let cmp = Lam(
            1,
            "x".into(),
            Box::new(Lam(2, "y".into(), Box::new(Local(1, "x".into())))),
        );
        for left in [vec![], vec![c("True")], vec![c("False"), c("True")]] {
            for n in 0..=3 {
                let (xs, ys) = (List(left.clone()), List(vec![c("False"); n]));
                for t in [
                    call(
                        "#cmp.scan",
                        [c("Bool"), cmp.clone(), xs.clone(), ys.clone()],
                    ),
                    call("#cmp.fits", [c("Bool"), xs, ys]),
                ] {
                    assert_eq!(fast.nf(&t), ordinary.nf(&t), "{t}");
                }
            }
        }
    }

    #[test]
    fn comparison_depends_on_computation_not_the_shape_of_the_body() {
        // Replay each alternate implementation before testing its equations.
        let mut base = Checker::default();
        base.prelude();
        base.list_operations.clear();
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
                    ItemKind::Signature(n, _) | ItemKind::Def(n, _) if matches!(n.as_str(), LIST_COMPARE | SAME_LENGTH)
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
            if from == "eq x y" || from == "pairs eq xs ys" {
                // Even mutually consistent changes must not authorize a loop
                // with reversed heads or a missing recursive tail call.
                let bad = PAIRS.replace(from, to);
                let err = env.check_pairs(&bad).unwrap_err();
                assert!(
                    err.to_string().contains("invalid head or tail order"),
                    "{err:#}"
                );
            }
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
