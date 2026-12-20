//! Small evidence derivations. Certificates carry no asserted types or terms:
//! the checker recovers every premise from the goal and the current telescope.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Proof {
    Refl,
    Local(usize),
    Chain(Vec<usize>),
    Element { local: usize, index: usize },
    All(Vec<Proof>),
    Member(usize),
    AddLeft(Box<Proof>),
    AddRight(Box<Proof>),
    Product(Box<Proof>, Box<Proof>),
    Tail(Box<Proof>),
    Compute,
}

// Trusted decisions on a normalized goal. No hypotheses or search here.
pub(super) fn computes(env: &Checker, goal: &Term) -> bool {
    match goal.named() {
        ("<", [Nat(a), Nat(b)]) => a < b,
        ("<=", [Nat(a), Nat(b)]) => a <= b,
        (">", [Nat(a), Nat(b)]) => a > b,
        (">=", [Nat(a), Nat(b)]) => a >= b,
        (">=" | "<=", [a, b]) if a == b => true,
        (">=", [_, Nat(n)]) if *n == Default::default() => true,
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
}
use Arg::*;

fn apply(env: &Checker, name: &str, args: &[Arg<'_>]) -> Option<Term> {
    let mut ty = env.globals.get(name)?.ty.clone();
    for arg in args {
        let Pi(_, i, _, domain, body) = ty else {
            return None;
        };
        ty = match arg {
            Value(x, a) if env.defeq(a, &domain) => body.subst(i, x),
            Fact(p)
                if env.defeq(p, &domain) && !body.any(&|t| matches!(t, Local(j, _) if *j == i)) =>
            {
                *body
            }
            _ => return None,
        };
    }
    Some(ty)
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
        head: Option<Term>,
        fact: Term,
    ) -> Option<Term> {
        let tail = List(self.xs[i + 1..].to_vec());
        let mut args = Vec::from(self.parameters());
        args.push(Value(&self.xs[i], self.a.clone()));
        args.push(Value(&tail, call("List", [self.a.clone()])));
        args.extend(head.map(Fact));
        args.push(Fact(fact));
        apply(env, name, &args)
    }

    fn introduce(&self, env: &Checker, proofs: &[Proof]) -> Option<Term> {
        if self.xs.len() != proofs.len() {
            return None;
        }
        let mut fact = apply(env, "#list.empty", &self.parameters())?;
        for (i, proof) in proofs.iter().enumerate().rev() {
            let head = self.p.clone().app(self.xs[i].clone());
            if !proof.checks(env, &head) {
                return None;
            }
            fact = self.step(env, "#list.prepend", i, Some(head), fact)?;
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
        let premise = |i: usize| {
            env.locals
                .get(i)
                .filter(|b| b.evidence)
                .map(|b| env.nf(&b.ty))
        };
        match (self, goal.named()) {
            (Self::Compute, _) => computes(env, &goal),
            (Self::Refl, ("=", [_, x, y])) => env.defeq(x, y),
            (Self::Local(i), _) => premise(*i).is_some_and(|p| env.defeq(&p, &goal)),
            (Self::Chain(path), ("=", [ty, x, y])) => {
                let mut here = x.clone();
                for &i in path {
                    let Some(edge) = premise(i) else { return false };
                    let ("=", [carrier, a, b]) = edge.named() else {
                        return false;
                    };
                    if !env.defeq(carrier, ty) {
                        return false;
                    }
                    here = if env.defeq(&here, a) {
                        b.clone()
                    } else if env.defeq(&here, b) {
                        a.clone()
                    } else {
                        return false;
                    };
                }
                env.defeq(&here, y)
            }
            (Self::Element { local, index }, _) => premise(*local)
                .and_then(|fact| All::view(&fact)?.project(env, &fact, *index))
                .is_some_and(|p| env.defeq(&p, &goal)),
            (Self::All(ps), _) => All::view(&goal)
                .and_then(|all| all.introduce(env, ps))
                .is_some_and(|p| env.defeq(&p, &goal)),
            (Self::Member(i), ("Member", [_, List(xs)])) => {
                member(env, xs, *i).is_some_and(|p| env.defeq(&p, &goal))
            }
            (_, (">", [x, Nat(n)])) if *n == Default::default() => {
                let positive = |proof: &Proof, v: &Term| {
                    proof.checks(env, &call(">", [v.clone(), Nat(n.clone())]))
                };
                match (self, x.named()) {
                    (Self::AddLeft(p), ("+", [a, _])) => positive(p, a),
                    (Self::AddRight(p), ("+", [_, b])) => positive(p, b),
                    (Self::Product(p, q), ("*", [a, b])) => positive(p, a) && positive(q, b),
                    _ => false,
                }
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
