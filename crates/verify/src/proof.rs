//! Small evidence derivations. Certificates carry no asserted types. Replay
//! recovers every premise from the goal and the current telescope.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Proof {
    Refl,
    Local(usize),
    Subst(Side, Box<Proof>, Box<Proof>),
    Chain(Option<usize>, Vec<Run>),
    Apply(Rule, Vec<Proof>),
}

// Apply a checked theorem to components of a well-typed goal or hypothesis.
// These judgments come from inversion, never from the certificate. In
// particular a normalized predicate need not synthesize a type on its own.
// An erased subderivation supplies only its conclusion, so the rest of the
// telescope must not depend on its proof term.
#[derive(Clone)]
enum Arg<'a> {
    Value(&'a Term, Term),
    Fact(Term),
    Derive(&'a Proof),
}
use Arg::*;

fn apply(env: &Checker, name: &str, args: &[Arg<'_>]) -> Option<Term> {
    // Only previously sealed proofs, never a predicate, a computational
    // global, or the declaration currently being checked.
    let theorem = env.globals.get(name)?;
    if theorem.role != Role::Theorem {
        return None;
    }
    instantiate(env, theorem.ty.clone(), args)
}

fn instantiate(env: &Checker, mut ty: Term, args: &[Arg<'_>]) -> Option<Term> {
    for arg in args {
        let Pi(_, i, _, domain, body) = ty else {
            return None;
        };
        ty = match arg {
            Value(x, a) if env.defeq(a, &domain) => env.subst(&body, i, x),
            Value(..) => return None,
            _ if body.free(i) => return None,
            Fact(p) if env.defeq(p, &domain) => *body,
            Derive(proof) if proof.checks(env, &domain) => *body,
            _ => return None,
        };
    }
    Some(ty)
}

// Invert a checked constant application. Even a higher-order argument
// reduced to a stuck match has a type in the original telescope.
fn arguments<'a>(env: &Checker, source: &'a Term) -> Option<Vec<Arg<'a>>> {
    let (head, xs) = source.named();
    if xs.is_empty() {
        return None;
    }
    let mut ty = env.globals.get(head)?.ty.clone();
    let mut args = Vec::new();
    for x in xs {
        let Pi(_, i, _, domain, rest) = ty else {
            return None;
        };
        args.push(Value(x, *domain));
        ty = env.subst(&rest, i, x);
    }
    Some(args)
}

// A certificate can refer to the arguments of the goal itself, or of one
// of its immediate operands. It cannot supply its own terms or their types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Rule {
    pub name: String,
    pub operand: Option<usize>,
}

impl Rule {
    pub(super) fn premises(&self, env: &Checker, goal: &Term) -> Option<Vec<Term>> {
        let source = match self.operand {
            None => goal,
            Some(i) => goal.named().1.get(i)?,
        };
        let args = arguments(env, source)?;
        let mut conclusion = apply(env, &self.name, &args)?;
        let mut premises = vec![];
        while let Pi(_, i, _, domain, body) = conclusion {
            // A subderivation is erased. Neither the next premise nor
            // the conclusion may depend on the missing witness.
            if body.free(i) {
                return None;
            }
            premises.push(*domain);
            conclusion = *body;
        }
        env.defeq(&conclusion, goal).then_some(premises)
    }
}

// A substitution motive can vary either endpoint of a typed equality.
// The other endpoint is recovered from the payload, not the certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Side {
    Left,
    Right,
}

fn premise(env: &Checker, slot: usize) -> Option<Term> {
    let b = env.locals.get(slot)?;
    (b.role == Role::Hypothesis).then(|| env.nf(&b.ty))
}

// A compact sequence of sealed applications. The last argument of the
// source is a literal list. Select earlier parameters, or the fields of
// its constructor at the current position. No predicate is privileged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Input {
    Param(usize),
    Head,
    Tail,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Run {
    pub name: &'static str,
    pub inputs: &'static [Input],
    pub positions: std::ops::Range<usize>,
    pub proofs: Vec<Proof>,
}

fn chain(env: &Checker, goal: &Term, local: Option<usize>, runs: &[Run]) -> Option<Term> {
    let source = match local {
        Some(i) => Some(premise(env, i)?),
        None => None,
    };
    let args = arguments(env, source.as_ref().unwrap_or(goal))?;
    let (Value(List(xs), list_ty), params) = args.split_last()? else {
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
                    Input::Param(k) => params.get(*k)?.clone(),
                    Input::Head => Value(xs.get(i)?, a.clone()),
                    Input::Tail => Value(tail.as_ref()?, list_ty.clone()),
                });
            }
            args.extend(run.proofs.get(j).map(Derive));
            args.extend(fact.take().map(Fact));
            fact = Some(apply(env, run.name, &args)?);
        }
    }
    fact
}

impl Proof {
    // Hypotheses and substitutions synthesize their conclusions without
    // seeing the goal. The carrier comes from an already typed equation:
    // it need not itself inhabit Type (e.g. a proposition or large family).
    fn infer(&self, env: &Checker) -> Option<Term> {
        let (side, witness, payload) = match self {
            Self::Local(slot) => return premise(env, *slot),
            Self::Subst(side, witness, payload) => (side, witness, payload),
            _ => return None,
        };
        let eq = witness.infer(env)?;
        let ("=", [a, from, to]) = eq.named() else {
            return None;
        };
        let (fixed, value) = if matches!(**payload, Self::Refl) {
            (from.clone(), Derive(payload))
        } else {
            let fact = payload.infer(env)?;
            let ("=", [carrier, x, y]) = fact.named() else {
                return None;
            };
            if !env.defeq(carrier, a) {
                return None;
            }
            let fixed = match side {
                Side::Left => y,
                Side::Right => x,
            };
            (fixed.clone(), Fact(fact))
        };
        let i = env.id();
        let var = Local(i, "w".into());
        let (lhs, rhs) = match side {
            Side::Left => (var, fixed),
            Side::Right => (fixed, var),
        };
        let motive = call("=", [a.clone(), lhs, rhs]);
        let family = Lam(i, "w".into(), Box::new(motive));
        let ty = kernel::substitution(env, a, from, to, c("Prop"));
        let domain = arrow(a.clone(), c("Prop"));
        let result = instantiate(env, ty, &[Value(&family, domain), Fact(eq), value])?;
        Some(env.nf(&result))
    }

    pub(super) fn checks(&self, env: &Checker, goal: &Term) -> bool {
        let goal = env.nf(goal);
        if goal.metas() {
            return false;
        }
        match (self, goal.named()) {
            (Self::Refl, ("=", [_, x, y])) => env.defeq(x, y),
            (Self::Local(_) | Self::Subst(..), _) => {
                self.infer(env).is_some_and(|p| env.defeq(&p, &goal))
            }
            (Self::Chain(local, runs), _) => {
                chain(env, &goal, *local, runs).is_some_and(|p| env.defeq(&p, &goal))
            }
            (Self::Apply(rule, proofs), _) => rule.premises(env, &goal).is_some_and(|ps| {
                ps.len() == proofs.len() && proofs.iter().zip(ps).all(|(p, ty)| p.checks(env, &ty))
            }),
            _ => false,
        }
    }
}
