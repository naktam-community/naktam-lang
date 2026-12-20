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

// Invert a checked constant application. Even a higher-order argument
// reduced to a stuck match has a type in the original telescope.
pub(super) fn arguments<'a>(env: &Checker, source: &'a Term) -> Option<Vec<(&'a Term, Term)>> {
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
        args.push((x, *domain));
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
        let theorem = env.globals.get(&self.name)?;
        if theorem.role != Role::Theorem {
            return None;
        }
        let mut conclusion = theorem.ty.clone();
        for (value, ty) in args {
            let Pi(_, i, _, domain, body) = conclusion else {
                return None;
            };
            if !env.compatible(&ty, &domain) {
                return None;
            }
            conclusion = env.subst(&body, i, value);
        }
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
        env.compatible(&conclusion, goal).then_some(premises)
    }
}

// A substitution motive can vary either endpoint of a typed equality.
// The other endpoint is recovered from the payload, not the certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Side {
    Left,
    Right,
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
