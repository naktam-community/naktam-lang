//! Untrusted proof search results. Expanded immediately in the originating
//! telescope; the kernel sees only applications and local variables.
use super::*;

pub(super) enum Proof {
    Refl,
    Local(usize),
    Equality(Vec<Edge>),
    Member(usize),
    Element { local: usize, index: usize },
    All(Vec<Proof>),
    Apply(Rule, Vec<Proof>),
}

// Invert a checked constant application. Even a higher-order argument
// reduced to a stuck match has a type in the original telescope.
fn arguments<'a>(env: &Checker, source: &'a Term) -> Option<Vec<(&'a Term, Term)>> {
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

// A rule can refer to the arguments of the goal itself, or of one
// of its immediate operands. It cannot supply its own terms or their types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Rule {
    pub name: String,
    pub operand: Option<usize>,
    pub arity: usize,
}

impl Rule {
    pub(super) fn values<'a>(&self, goal: &'a Term) -> Option<&'a [Term]> {
        self.source(goal)?.named().1.get(..self.arity)
    }
    fn source<'a>(&self, goal: &'a Term) -> Option<&'a Term> {
        match self.operand {
            None => Some(goal),
            Some(i) => goal.named().1.get(i),
        }
    }
    pub(super) fn premises(&self, env: &Checker, goal: &Term) -> Option<Vec<Term>> {
        let args = arguments(env, self.source(goal)?)?;
        let args = args.get(..self.arity)?;
        let theorem = env.globals.get(&self.name)?;
        if theorem.role != Role::Theorem {
            return None;
        }
        let mut conclusion = theorem.ty.clone();
        for &(value, ref ty) in args {
            let Pi(_, i, _, domain, body) = conclusion else {
                return None;
            };
            if !env.compatible(ty, &domain) {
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Edge {
    pub slot: usize,
    pub reverse: bool,
}
