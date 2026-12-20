//! A split at D (n + k) cannot omit a handler. Abstract each natural
//! index i and return (i === n + k) -> R. At the call site the extra
//! arguments are reflexivity or proofs from an enclosing handler.
//! Neither disjointness nor offset cancellation in the source checker is
//! evidence for the generated term.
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

// A branch-local fact n === t, with its actual proof. Never replace an
// index in a field type just because source coverage forced its value.
pub(super) type Facts = BTreeMap<Id, (Term, Term)>;

struct Target {
    pos: usize,
    carrier: Term,
    target: Term,
    witness: Term,
}

pub(super) struct Transport {
    targets: Vec<Target>,
    kind: Elimination,
}

impl Transport {
    pub(super) fn new(
        env: &Checker,
        family: &str,
        params: &[Term],
        indices: &[Term],
        kind: Elimination,
        facts: &Facts,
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
                let index = env.nf(index);
                let (target, witness) = match &index {
                    Local(i, _) if *a == c("Nat") && facts.contains_key(i) => facts[i].clone(),
                    _ => (index, c("#proof")),
                };
                targets.push(Target {
                    pos: j,
                    carrier: *a,
                    target,
                    witness,
                });
            }
            ty = *b;
        }
        (!targets.is_empty()).then_some(Self { targets, kind })
    }

    pub(super) fn motive(&self, indices: &[Term], result: Term) -> Term {
        self.targets.iter().rev().fold(result, |result, t| {
            arrow(
                call(
                    "=",
                    [t.carrier.clone(), indices[t.pos].clone(), t.target.clone()],
                ),
                result,
            )
        })
    }

    pub(super) fn apply(&self, term: Term) -> Term {
        self.targets
            .iter()
            .fold(term, |t, x| t.app(x.witness.clone()))
    }

    pub(super) fn handler(
        &self,
        env: &Checker,
        actual: &[Term],
        goal: &Term,
        facts: &Facts,
        branch: impl FnOnce(&Facts) -> Option<Term>,
    ) -> Option<Term> {
        let eqs: Vec<_> = self.targets.iter().map(|_| env.var()).collect();
        let mut rewrites = vec![];
        let mut facts = facts.clone();
        for (t, eq) in self.targets.iter().zip(&eqs) {
            let (carrier, target) = (&t.carrier, &t.target);
            let index = env.nf(actual.get(t.pos)?);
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
            if let Some((from, to, proof)) = cancel(env, &index, target, eq) {
                if let Local(i, _) = from {
                    facts.insert(i, (to.clone(), proof.clone()));
                }
                if let Local(i, _) = to {
                    rewrites.push((i, carrier, from, to, proof));
                }
            }
        }
        // Produce R m₁ m₂ ... and restore one index at a time. A motive
        // for an inner transport includes the earlier specializations.
        let mut body = branch(&facts)?;
        let mut ty = goal.clone();
        let mut steps = vec![];
        for (i, carrier, from, to, proof) in rewrites {
            // A local annotation in the handler may depend on the forced
            // index even when the overall result type does not.
            if !ty.free(i) && !body.free(i) {
                continue;
            }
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
    if matches!(actual, Local(..)) || matches!(target, Local(..)) {
        return Some((actual.clone(), target.clone(), eq.clone()));
    }
    let (m, n, offset) = match (env.offset(actual), env.offset(target)) {
        (Some((m, k)), Some((n, l))) if k == l => (m.clone(), n.clone(), k),
        (Some((m, k)), _)
            if let Nat(l) = target
                && l >= k =>
        {
            (m.clone(), Nat(l - k), k)
        }
        (_, Some((n, k)))
            if let Nat(l) = actual
                && l >= k =>
        {
            (Nat(l - k), n.clone(), k)
        }
        _ => return None,
    };
    let lemma = if *offset == 1u8.into() {
        c("#index.cancel")
    } else {
        c("#index.cancelOffset").app(Nat(offset.clone()))
    };
    let proof = lemma.app(m.clone()).app(n.clone()).app(eq.clone());
    Some((m, n, proof))
}
