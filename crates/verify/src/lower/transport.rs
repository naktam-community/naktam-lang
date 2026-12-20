//! A split at D (n + k) cannot omit a handler. Abstract each natural
//! index i and return (i === n + k) -> R. At the call site the extra
//! arguments are reflexivity. Neither disjointness nor offset cancellation
//! in the source checker is evidence for the generated term.
use super::*;

impl Checker {
    // Offset cancellation is proved by induction. Hide the checked proof
    // so conversion cannot start a unary recursion on the literal offset.
    pub(crate) fn offset_lemmas(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("../offsets.nk"))?;
        let mut names = declarations(&file, Some("#index"));
        names.insert("cancel".into(), "#index.cancel".into());
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        Ok(())
    }
}

pub(super) struct Transport {
    // Positions are relative to the family indices, not the parameters.
    targets: Vec<(usize, Term, Term)>,
    kind: Elimination,
}

impl Transport {
    pub(super) fn new(
        env: &Checker,
        family: &str,
        params: &[Term],
        indices: &[Term],
        kind: Elimination,
    ) -> Option<Self> {
        let mut ty = env.globals[family].ty.clone();
        for x in params {
            let Pi(_, i, _, _, b) = ty else { return None };
            ty = env.subst(&b, i, x);
        }
        let mut targets = vec![];
        for (j, index) in indices.iter().enumerate() {
            let Pi(_, _, _, a, b) = ty else { return None };
            if *a == c("Nat") || *a == c("Type") {
                targets.push((j, *a, env.nf(index)));
            }
            ty = *b;
        }
        (!targets.is_empty()).then_some(Self { targets, kind })
    }

    pub(super) fn motive(&self, indices: &[Term], result: Term) -> Term {
        self.targets
            .iter()
            .rev()
            .fold(result, |result, (j, carrier, target)| {
                arrow(
                    call("=", [carrier.clone(), indices[*j].clone(), target.clone()]),
                    result,
                )
            })
    }

    pub(super) fn apply(&self, term: Term) -> Term {
        self.targets.iter().fold(term, |t, _| t.app(c("#proof")))
    }

    pub(super) fn handler(
        &self,
        env: &Checker,
        actual: &[Term],
        goal: &Term,
        branch: impl FnOnce() -> Option<Term>,
    ) -> Option<Term> {
        let eqs: Vec<_> = self.targets.iter().map(|_| env.var()).collect();
        let mut rewrites = vec![];
        for ((j, carrier, target), eq) in self.targets.iter().zip(&eqs) {
            let index = env.nf(actual.get(*j)?);
            if *carrier == c("Type") {
                if let Local(i, _) = target
                    && goal.free(*i)
                {
                    rewrites.push((*i, carrier, index, target.clone(), eq.clone()));
                }
                continue;
            }
            let zero = Nat(0u8.into());
            let clash = if index == zero {
                positive(env, target, eq.clone())
            } else if *target == zero {
                let reversed = call("sym", [c("Nat"), index.clone(), zero, eq.clone()]);
                positive(env, &index, reversed)
            } else {
                None
            };
            if let Some((pred, proof)) = clash {
                let absurd = if self.kind == Elimination::Rec {
                    "#index.absurd"
                } else {
                    "#index.clash"
                };
                let body = call(absurd, [pred, proof, goal.clone()]);
                return Some(lambdas(eqs.into_iter(), body));
            }
            if let Some((from, to @ Local(i, _), proof)) = cancel(env, &index, target, eq)
                && goal.free(i)
            {
                rewrites.push((i, carrier, from, to, proof));
            }
        }
        // Produce R m₁ m₂ ... and restore one index at a time. A motive
        // for an inner transport includes the earlier specializations.
        let mut body = branch()?;
        let mut ty = goal.clone();
        let mut steps = vec![];
        for (i, carrier, from, to, proof) in rewrites {
            let x = env.var();
            let family = lambdas([x.clone()].into_iter(), env.subst(&ty, i, &x));
            ty = env.subst(&ty, i, &from);
            body = env.subst(&body, i, &from);
            steps.push((carrier, from, to, family, proof));
        }
        let op = if self.kind == Elimination::Rec {
            "transport"
        } else {
            "rewrite"
        };
        for (carrier, from, to, family, proof) in steps.into_iter().rev() {
            // Type is not a small parameter to `transport`. Its checked
            // specialization to the identity family is `cast`.
            body = if *carrier == c("Type") {
                let sort = c(if self.kind == Elimination::Rec {
                    "Type"
                } else {
                    "Prop"
                });
                call(
                    "#subst",
                    [carrier.clone(), from, to, sort, family, proof, body],
                )
            } else {
                call(op, [carrier.clone(), from, to, family, proof, body])
            };
        }
        Some(lambdas(eqs.into_iter(), body))
    }
}

// Given 0 === t, produce 0 === NatSucc pred. The neutral m + 2 is
// intentionally not definitionally NatSucc (m + 1) in compact conversion.
fn positive(env: &Checker, t: &Term, eq: Term) -> Option<(Term, Term)> {
    if let Nat(n) = t
        && *n != Default::default()
    {
        return Some((Nat(n - 1u8), eq));
    }
    let (m, k) = env.offset(t)?;
    if *k == 1u8.into() {
        return Some((m.clone(), eq));
    }
    if *k == Default::default() {
        return None;
    }
    let prev = Nat(k - 1u8);
    let pred = call("+", [m.clone(), prev.clone()]);
    let step = call("#index.step", [m.clone(), prev]);
    let succ = c("NatSucc").app(pred.clone());
    Some((
        pred,
        call(
            "trans",
            [c("Nat"), Nat(0u8.into()), t.clone(), succ, eq, step],
        ),
    ))
}

fn cancel(env: &Checker, actual: &Term, target: &Term, eq: &Term) -> Option<(Term, Term, Term)> {
    if matches!(target, Local(..)) {
        return Some((actual.clone(), target.clone(), eq.clone()));
    }
    let (n, offset) = env.offset(target)?;
    let m = match actual {
        Nat(k) if k >= offset => Nat(k - offset),
        _ => {
            let (m, k) = env.offset(actual)?;
            if offset != k {
                return None;
            }
            m.clone()
        }
    };
    let lemma = if *offset == 1u8.into() {
        c("#index.cancel")
    } else {
        c("#index.cancelOffset").app(Nat(offset.clone()))
    };
    let proof = lemma.app(m.clone()).app(n.clone()).app(eq.clone());
    Some((m, n.clone(), proof))
}
