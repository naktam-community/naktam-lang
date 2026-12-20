//! Stream ordinary applications rather than building a deeply nested proof
//! tree. A checked node used in a nondependent position needs only its type.
use super::*;
use Argument::{Derive, Fact, Value};
use proof::{Input, Proof, Run, Side, arguments};

// A shared argument is a judgment already obtained by inversion or by
// checking an earlier node. Its term may be discarded only when the range
// does not depend on it. The input language cannot construct these nodes.
enum Argument<'a> {
    Value(&'a Term, Term),
    Fact(Term),
    Derive(&'a proof::Proof),
}

impl Kernel {
    fn spine<'a>(
        &mut self,
        mut ty: Term,
        args: impl IntoIterator<Item = Argument<'a>>,
    ) -> Checked<Term> {
        for arg in args {
            let Pi(_, i, _, a, b) = ty else {
                bail!("not a function: {ty}")
            };
            let value = match arg {
                Argument::Value(x, ty) => {
                    self.convert(&ty, &a)?;
                    Some(x)
                }
                Argument::Fact(ty) => {
                    self.convert(&ty, &a)?;
                    None
                }
                Argument::Derive(p) => {
                    ensure!(self.proves(p, &a), "invalid premise");
                    None
                }
            };
            ty = match value {
                Some(x) if i != 0 => self.env.subst(&b, i, x),
                None if b.free(i) => bail!("dependent use of erased proof"),
                _ => *b,
            };
        }
        Ok(ty)
    }

    fn hypothesis(&mut self, slot: usize) -> Option<Term> {
        let binding = self.env.locals.get(slot)?;
        if binding.role != Role::Hypothesis {
            return None;
        }
        let var = binding.value.clone();
        let ty = self.infer(&var).ok()?;
        Some(self.env.simplify(&ty))
    }

    fn theorem(&mut self, name: &str, args: Vec<Argument<'_>>) -> Option<Term> {
        let binding = self.env.globals.get(name)?;
        if binding.role != Role::Theorem {
            return None;
        }
        self.spine(binding.ty.clone(), args).ok()
    }

    pub(super) fn proves(&mut self, proof: &Proof, want: &Term) -> bool {
        #[cfg(test)]
        let old = proof.legacy_checks(&self.env, want);
        let ok = self.derive(proof, want).is_some();
        #[cfg(test)]
        assert_eq!(ok, old, "evidence replay changed for {want}: {proof:?}");
        ok
    }

    fn derive(&mut self, proof: &Proof, want: &Term) -> Option<()> {
        if matches!(proof, Proof::Refl) {
            return self.check(&c("#proof"), want).ok();
        }
        let goal = self.env.simplify(want);
        if goal.metas() {
            return None;
        }
        let got = match proof {
            Proof::Apply(rule, premises) => {
                let source = match rule.operand {
                    None => &goal,
                    Some(i) => goal.named().1.get(i)?,
                };
                let args = arguments(&self.env, source)?
                    .into_iter()
                    .map(|(x, ty)| Value(x, ty))
                    .chain(premises.iter().map(Derive))
                    .collect();
                let result = self.theorem(&rule.name, args)?;
                if matches!(result, Pi(..)) {
                    return None;
                }
                result
            }
            Proof::Chain(local, runs) => self.chain(&goal, *local, runs)?,
            _ => self.equation(proof)?,
        };
        self.convert(&got, &goal).ok()
    }

    fn chain(&mut self, goal: &Term, local: Option<usize>, runs: &[Run]) -> Option<Term> {
        let source = match local {
            Some(i) => Some(self.hypothesis(i)?),
            None => None,
        };
        let args = arguments(&self.env, source.as_ref().unwrap_or(goal))?;
        let ((List(xs), list_ty), params) = args.split_last()? else {
            return None;
        };
        let ("List", [a]) = list_ty.named() else {
            return None;
        };
        // From a hypothesis, walk forwards; to build a goal, work backwards.
        // A run stores a repeated application once, even for a long manifest.
        let mut fact = source.clone();
        for run in runs {
            let range = run.positions.clone();
            if range.start > range.end
                || range.end > xs.len() + 1
                || !run.proofs.is_empty() && run.proofs.len() != range.len()
            {
                return None;
            }
            for offset in 0..range.len() {
                let j = if local.is_some() {
                    offset
                } else {
                    range.len() - 1 - offset
                };
                let i = range.start + j;
                let tail = xs
                    .get(i + 1..)
                    .filter(|_| run.inputs.contains(&Input::Tail))
                    .map(|suffix| List(suffix.to_vec()));
                let mut args = Vec::new();
                for input in run.inputs {
                    args.push(match input {
                        Input::Param(k) => {
                            let (x, ty) = params.get(*k)?;
                            Value(x, ty.clone())
                        }
                        Input::Head => Value(xs.get(i)?, a.clone()),
                        Input::Tail => Value(tail.as_ref()?, list_ty.clone()),
                    });
                }
                args.extend(run.proofs.get(j).map(Derive));
                args.extend(fact.take().map(Fact));
                fact = Some(self.theorem(run.name, args)?);
            }
        }
        fact
    }

    // Hypotheses and substitutions synthesize their conclusions without
    // seeing the goal. The carrier comes from an already typed equation:
    // it need not itself inhabit Type (e.g. a proposition or large family).
    fn equation(&mut self, proof: &Proof) -> Option<Term> {
        let (side, witness, payload) = match proof {
            Proof::Local(slot) => return self.hypothesis(*slot),
            Proof::Subst(side, witness, payload) => (side, witness, payload),
            _ => return None,
        };
        let eq = self.equation(witness)?;
        let ("=", [a, from, to]) = eq.named() else {
            return None;
        };
        let (fixed, value) = if matches!(**payload, Proof::Refl) {
            (from.clone(), Derive(payload))
        } else {
            let fact = self.equation(payload)?;
            let ("=", [carrier, x, y]) = fact.named() else {
                return None;
            };
            if !self.env.compatible(carrier, a) {
                return None;
            }
            let fixed = match side {
                Side::Left => y,
                Side::Right => x,
            };
            (fixed.clone(), Fact(fact))
        };
        let i = self.env.id();
        let var = Local(i, "w".into());
        let (lhs, rhs) = match side {
            Side::Left => (var, fixed),
            Side::Right => (fixed, var),
        };
        let motive = call("=", [a.clone(), lhs, rhs]);
        let family = Lam(i, "w".into(), Box::new(motive));
        let ty = substitution(&self.env, a, from, to, c("Prop"));
        // Both endpoints are known at a by inversion. Do not synthesize
        // the normalized fixed endpoint again: it may be a stuck match.
        // See Evidence.motive_typed for the corresponding formation rule.
        let domain = arrow(a.clone(), c("Prop"));
        let result = self
            .spine(ty, [Value(&family, domain), Fact(eq), value])
            .ok()?;
        Some(self.env.simplify(&result))
    }
}
