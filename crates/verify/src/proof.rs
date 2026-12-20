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
    Strict(num_bigint::BigUint),
    NonStrict,
    AddLeft(Box<Proof>),
    AddRight(Box<Proof>),
    Product(Box<Proof>, Box<Proof>),
    Tail(Box<Proof>),
    Compute,
}

// Trusted decisions on a normalized goal. No hypotheses or search here.
pub(super) fn computes(env: &Checker, goal: &Term) -> bool {
    match goal.named() {
        ("Missing", [Row(fs), Text(k)]) => !fs.contains_key(k),
        ("HasField", [Row(fs), Text(k), t]) => fs.get(k).is_some_and(|v| env.defeq(v, t)),
        ("HasField", [row, Text(k), t]) => {
            matches!(row.named(), ("extend", [Text(key), v, _]) if key == k && env.defeq(v, t))
        }
        _ => false,
    }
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
    instantiate(env, env.globals.get(name)?.ty.clone(), args)
}

fn instantiate(env: &Checker, mut ty: Term, args: &[Arg<'_>]) -> Option<Term> {
    for arg in args {
        let Pi(_, i, _, domain, body) = ty else {
            return None;
        };
        ty = match arg {
            Value(x, a) if env.defeq(a, &domain) => body.subst(i, x),
            Value(..) => return None,
            _ if body.any(&|t| matches!(t, Local(j, _) if *j == i)) => return None,
            Fact(p) if env.defeq(p, &domain) => *body,
            Derive(proof) if proof.checks(env, &domain) => *body,
            _ => return None,
        };
    }
    Some(ty)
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
            (Self::Compute, _) => computes(env, &goal),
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
            (_, (op, [x, y])) if let Some(intro) = order_intro(op) => {
                let nat = |n| Value(n, c("Nat"));
                let result = match (self, x.named()) {
                    (Self::Strict(d), _) => apply(
                        env,
                        intro,
                        &[nat(x), nat(y), nat(&Nat(d.clone())), Derive(&Proof::Refl)],
                    ),
                    (Self::NonStrict, _) => {
                        apply(env, intro, &[nat(x), nat(y), Derive(&Proof::Refl)])
                    }
                    (Self::AddLeft(p), ("+", [a, b])) => {
                        apply(env, "#order.addLeft", &[nat(a), nat(b), Derive(p)])
                    }
                    (Self::AddRight(p), ("+", [a, b])) => {
                        apply(env, "#order.addRight", &[nat(a), nat(b), Derive(p)])
                    }
                    (Self::Product(p, q), ("*", [a, b])) => apply(
                        env,
                        "#order.product",
                        &[nat(a), nat(b), Derive(p), Derive(q)],
                    ),
                    _ => None,
                };
                result.is_some_and(|p| env.defeq(&p, &goal))
            }
            (Self::Tail(proof), ("HasField", [row, Text(k), t])) => {
                let ("extend", [Text(key), _, rest]) = row.named() else {
                    return false;
                };
                key != k
                    && proof.checks(
                        env,
                        &call("HasField", [rest.clone(), Text(k.clone()), t.clone()]),
                    )
            }
            _ => false,
        }
    }
}
