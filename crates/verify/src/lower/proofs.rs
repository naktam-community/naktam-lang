//! Untrusted expansion, while the original local telescope is still in
//! scope. Match lowering moves binders, so a positional certificate cannot
//! be copied into an eliminator. Propose ordinary terms instead. The probe
//! and replay both check them; neither imports this expansion table.
use super::*;
use proof::{Input, Proof, Side};

impl Checker {
    pub(crate) fn propose_proof(&mut self, id: Id, proof: &Proof, goal: &Term) {
        if self.proof_terms.is_none() || matches!(proof, Proof::Refl) {
            return;
        }
        let Some(mut term) = self.proof_term(proof, goal, &mut 64) else {
            return;
        };
        if self.expand_evidence && matches!(term, Local(..)) {
            term = call("#evidence.retain", [self.zonk(goal), term]);
        }
        if let Some(terms) = &mut self.proof_terms {
            terms.insert(id, term);
        }
    }

    // A normalized fold can leave `(x => y => ...) a b` under its
    // handler lambdas. A bare inner lambda has no synthesizable type.
    // Contract only local arguments: no duplication of computations.
    fn open_callbacks(&self, t: &Term) -> Term {
        if let App(f, args) = t
            && matches!(**f, Lam(..))
        {
            let mut head = *f.clone();
            for (j, arg) in args.iter().enumerate() {
                match (&head, arg) {
                    (Lam(i, _, body), Local(..)) => head = self.subst(body, *i, arg),
                    _ => {
                        return args[j..]
                            .iter()
                            .map(|x| self.open_callbacks(x))
                            .fold(head, Term::app);
                    }
                }
            }
            return self.open_callbacks(&head);
        }
        t.map_children(|x| self.open_callbacks(x))
    }

    fn proof_term(&self, proof: &Proof, goal: &Term, budget: &mut usize) -> Option<Term> {
        *budget = budget.checked_sub(1)?;
        match proof {
            Proof::Refl => Some(
                self.law_witness(&self.nf(goal))
                    .unwrap_or_else(|| c("#proof")),
            ),
            Proof::Local(slot) => Some(self.locals.get(*slot)?.value.clone()),
            Proof::Subst(..) => Some(self.equation_term(proof, budget)?.0),
            Proof::Apply(rule, premises) => {
                let goal = self.simplify(goal);
                let source = match rule.operand {
                    None => &goal,
                    Some(i) => goal.named().1.get(i)?,
                };
                let mut term = call(
                    &rule.name,
                    source.named().1.iter().map(|x| self.open_callbacks(x)),
                );
                for (p, ty) in premises.iter().zip(rule.premises(self, &goal)?) {
                    term = term.app(self.proof_term(p, &ty, budget)?);
                }
                Some(term)
            }
            Proof::Chain(local, runs) => {
                let (source, mut fact) = match local {
                    Some(i) => {
                        let b = self.locals.get(*i)?;
                        (self.simplify(&b.ty), Some(b.value.clone()))
                    }
                    None => (self.simplify(goal), None),
                };
                let (List(xs), params) = source.named().1.split_last()? else {
                    return None;
                };
                // Bound both nesting and copying of list suffixes. Long
                // manifests remain in their original streaming representation.
                *budget = budget.checked_sub(xs.len())?;
                for run in runs {
                    let len = run.positions.len();
                    *budget = budget.checked_sub(len)?;
                    for step in 0..len {
                        let j = if local.is_some() {
                            step
                        } else {
                            len - 1 - step
                        };
                        let i = run.positions.start + j;
                        let mut term = c(run.name);
                        for input in run.inputs {
                            term = term.app(match input {
                                Input::Param(k) => params.get(*k)?.clone(),
                                Input::Head => xs.get(i)?.clone(),
                                Input::Tail => List(xs.get(i + 1..)?.to_vec()),
                            });
                        }
                        if let Some(p) = run.proofs.get(j) {
                            let mut ty = self.globals.get(run.name)?.ty.clone();
                            for x in term.named().1 {
                                let Pi(_, id, _, _, rest) = ty else {
                                    return None;
                                };
                                ty = self.subst(&rest, id, x);
                            }
                            let Pi(_, _, _, premise, _) = ty else {
                                return None;
                            };
                            term = term.app(self.proof_term(p, &premise, budget)?);
                        }
                        if let Some(prev) = fact.take() {
                            term = term.app(prev);
                        }
                        fact = Some(term);
                    }
                }
                fact
            }
        }
    }

    // Search builds directed paths from symmetry and transitivity. Use
    // their checked signatures, never a guessed type for an erased step.
    fn equation_term(&self, proof: &Proof, budget: &mut usize) -> Option<(Term, Term)> {
        *budget = budget.checked_sub(1)?;
        match proof {
            Proof::Local(slot) => {
                let b = self.locals.get(*slot)?;
                Some((b.value.clone(), self.simplify(&b.ty)))
            }
            Proof::Subst(side, witness, payload) => {
                let (h, eq) = self.equation_term(witness, budget)?;
                let ("=", [a, y, z]) = eq.named() else {
                    return None;
                };
                match side {
                    Side::Left if matches!(**payload, Proof::Refl) => Some((
                        call("sym", [a.clone(), y.clone(), z.clone(), h]),
                        call("=", [a.clone(), z.clone(), y.clone()]),
                    )),
                    Side::Right => {
                        let (p, left) = self.equation_term(payload, budget)?;
                        let ("=", [_, x, _]) = left.named() else {
                            return None;
                        };
                        Some((
                            call("trans", [a.clone(), x.clone(), y.clone(), z.clone(), p, h]),
                            call("=", [a.clone(), x.clone(), z.clone()]),
                        ))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // Only an erased induction can use arbitrary local proof terms.
    // Elsewhere require a sealed head: evaluation stops before evaluating
    // its arguments, just as it would for the original certificate.
    pub(crate) fn expanded_proofs(&self, value: &Term, induction: bool) -> Option<Term> {
        let terms = self.proof_terms.as_ref().filter(|p| !p.is_empty())?;
        fn expand(env: &Checker, terms: &BTreeMap<Id, Term>, induction: bool, t: &Term) -> Term {
            if let Certificate(i) = t
                && let Some(term) = terms.get(i)
                && (induction
                    || env
                        .globals
                        .get(term.named().0)
                        .is_some_and(|b| b.role == Role::Theorem))
            {
                return term.clone();
            }
            t.map_children(|x| expand(env, terms, induction, x))
        }
        Some(expand(self, terms, induction, value))
    }
}
