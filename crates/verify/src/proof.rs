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
            (Self::Element { local, index }, _) => premise(*local).is_some_and(|fact| {
                let ("All", [_, p, List(xs)]) = fact.named() else {
                    return false;
                };
                xs.get(*index)
                    .is_some_and(|x| env.defeq(&p.clone().app(x.clone()), &goal))
            }),
            (Self::All(ps), ("All", [_, p, List(xs)])) => {
                ps.len() == xs.len()
                    && ps
                        .iter()
                        .zip(xs)
                        .all(|(proof, x)| proof.checks(env, &p.clone().app(x.clone())))
            }
            (Self::Member(i), ("Member", [key, List(keys)])) => keys.get(*i) == Some(key),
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
