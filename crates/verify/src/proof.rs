//! Small evidence derivations. Certificates carry no asserted types. Replay
//! recovers every premise from the goal and the current telescope.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Proof {
    Refl,
    Local(usize),
    Equality(Equality),
    Element { local: usize, index: usize },
    All(Vec<Proof>),
    Member(usize),
    Apply(Rule, Vec<Proof>),
}

// Apply a checked theorem to components of a well-typed goal or hypothesis.
// These judgments come from inversion, never from the certificate. In
// particular a normalized predicate need not synthesize a type on its own.
// An erased subderivation supplies only its conclusion, so the rest of the
// telescope must not depend on its proof term.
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
    if !theorem.evidence {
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
        // Invert an already typed constant application. A normalized
        // argument (e.g. a stuck match) need not synthesize on its own.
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

// Search chooses the orientation and parenthesization. Replay synthesizes a
// proposition bottom up, without seeing either endpoint of the requested goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Equality {
    Hyp(usize),
    Sym(Box<Self>),
    Trans(Box<Self>, Box<Self>),
}

fn premise(env: &Checker, slot: usize) -> Option<Term> {
    let b = env.locals.get(slot)?;
    b.evidence.then(|| env.nf(&b.ty))
}

impl Equality {
    fn infer(&self, env: &Checker) -> Option<Term> {
        match self {
            Self::Hyp(slot) => {
                let p = premise(env, *slot)?;
                matches!(p.named(), ("=", [_, _, _])).then_some(p)
            }
            Self::Sym(eq) => step(env, "sym", &eq.infer(env)?, None),
            Self::Trans(left, right) => {
                step(env, "trans", &left.infer(env)?, Some(&right.infer(env)?))
            }
        }
    }
}

// Instantiate only the equality fragment of the Naktam proof. In particular
// we never claim that the carrier of an arbitrary equation inhabits Type:
// it may itself be a proposition, Type, or even a large function space.
fn step(env: &Checker, name: &str, p: &Term, q: Option<&Term>) -> Option<Term> {
    let ("=", [a, x, y]) = p.named() else {
        return None;
    };
    let z = match q {
        Some(q) => {
            let ("=", [carrier, _, z]) = q.named() else {
                return None;
            };
            if !env.defeq(carrier, a) {
                return None;
            }
            Some(z)
        }
        None => None,
    };
    let ("#subst", [carrier, from, to, sort, Lam(i, _, body), witness, payload]) =
        env.equality_steps.get(name)?.named()
    else {
        return None;
    };
    let ("=", [domain, lhs, rhs]) = body.named() else {
        return None;
    };
    if carrier != &c("#a") || domain != carrier || sort != &c("Prop") {
        return None;
    }
    let point = |t: &Term| match t.named() {
        ("#x", []) => Some(x),
        ("#y", []) => Some(y),
        ("#z", []) => z,
        _ => None,
    };
    let proof = |t: &Term| match t.named() {
        ("#p", []) => Some(p),
        ("#q", []) => q,
        _ => None,
    };
    let j = env.id();
    let endpoint = |t: &Term| match t {
        Local(k, _) if k == i => Some(Local(j, "w".into())),
        _ => point(t).cloned(),
    };
    let motive = call("=", [a.clone(), endpoint(lhs)?, endpoint(rhs)?]);
    let family = Lam(j, "w".into(), Box::new(motive));
    let from = point(from)?;
    let ty = kernel::substitution(env, a, from, point(to)?, sort.clone());
    let value = if payload == &c("#proof") {
        let goal = family.clone().app(from.clone());
        Proof::Refl.checks(env, &goal).then_some(goal)?
    } else {
        proof(payload)?.clone()
    };
    let result = instantiate(
        env,
        ty,
        &[
            Value(&family, arrow(a.clone(), sort.clone())),
            Fact(proof(witness)?.clone()),
            Fact(value),
        ],
    )?;
    Some(env.nf(&result))
}

fn member(env: &Checker, xs: &[Term], index: usize) -> Option<Term> {
    let k = xs.get(index)?;
    let text = || c("Text");
    let texts = || call("List", [text()]);
    let suffix = |i| List(xs[i..].to_vec());
    let mut fact = apply(
        env,
        "#list.here",
        &[Value(k, text()), Value(&suffix(index + 1), texts())],
    )?;
    for i in (0..index).rev() {
        fact = apply(
            env,
            "#list.there",
            &[
                Value(k, text()),
                Value(&xs[i], text()),
                Value(&suffix(i + 1), texts()),
                Fact(fact),
            ],
        )?;
    }
    Some(fact)
}

struct All<'a> {
    a: &'a Term,
    p: &'a Term,
    xs: &'a [Term],
}

impl<'a> All<'a> {
    fn view(ty: &'a Term) -> Option<Self> {
        let ("All", [a, p, List(xs)]) = ty.named() else {
            return None;
        };
        Some(Self { a, p, xs })
    }

    fn parameters(&self) -> [Arg<'_>; 2] {
        [
            Value(self.a, c("Type")),
            Value(self.p, arrow(self.a.clone(), c("Prop"))),
        ]
    }

    fn step(
        &self,
        env: &Checker,
        name: &str,
        i: usize,
        head: Option<&Proof>,
        fact: Term,
    ) -> Option<Term> {
        let tail = List(self.xs[i + 1..].to_vec());
        let mut args = Vec::from(self.parameters());
        args.push(Value(&self.xs[i], self.a.clone()));
        args.push(Value(&tail, call("List", [self.a.clone()])));
        args.extend(head.map(Derive));
        args.push(Fact(fact));
        apply(env, name, &args)
    }

    fn introduce(&self, env: &Checker, proofs: &[Proof]) -> Option<Term> {
        if self.xs.len() != proofs.len() {
            return None;
        }
        let mut fact = apply(env, "#list.empty", &self.parameters())?;
        for (i, proof) in proofs.iter().enumerate().rev() {
            fact = self.step(env, "#list.prepend", i, Some(proof), fact)?;
        }
        Some(fact)
    }

    fn project(&self, env: &Checker, source: &Term, index: usize) -> Option<Term> {
        self.xs.get(index)?;
        let mut fact = source.clone();
        for i in 0..index {
            fact = self.step(env, "#list.tail", i, None, fact)?;
        }
        self.step(env, "#list.head", index, None, fact)
    }
}

impl Proof {
    pub(super) fn checks(&self, env: &Checker, goal: &Term) -> bool {
        let goal = env.nf(goal);
        if goal.metas() {
            return false;
        }
        match (self, goal.named()) {
            (Self::Refl, ("=", [_, x, y])) => env.defeq(x, y),
            (Self::Local(i), _) => premise(env, *i).is_some_and(|p| env.defeq(&p, &goal)),
            (Self::Equality(eq), _) => eq.infer(env).is_some_and(|p| env.defeq(&p, &goal)),
            (Self::Element { local, index }, _) => premise(env, *local)
                .and_then(|fact| All::view(&fact)?.project(env, &fact, *index))
                .is_some_and(|p| env.defeq(&p, &goal)),
            (Self::All(ps), _) => All::view(&goal)
                .and_then(|all| all.introduce(env, ps))
                .is_some_and(|p| env.defeq(&p, &goal)),
            (Self::Member(i), ("Member", [_, List(xs)])) => {
                member(env, xs, *i).is_some_and(|p| env.defeq(&p, &goal))
            }
            (Self::Apply(rule, proofs), _) => rule.premises(env, &goal).is_some_and(|ps| {
                ps.len() == proofs.len() && proofs.iter().zip(ps).all(|(p, ty)| p.checks(env, &ty))
            }),
            _ => false,
        }
    }
}
