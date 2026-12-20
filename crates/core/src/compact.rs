pub const ZERO: &str = "NatZero";
pub const SUCC: &str = "NatSucc";
pub const NIL: &str = "ListNil";
pub const CONS: &str = "ListCons";
pub const QUOTIENT: &str = "#nat.quotient";

use crate::term::{Phase, Term, Term::*};
use num_bigint::BigUint;
use std::collections::BTreeMap;

// Schemas, record terms and runtime bindings must agree on field names,
// absence and shadowing. Copy bindings, never force their payloads.
pub fn select<T: Clone>(
    fields: &BTreeMap<String, T>,
    source: &str,
    target: &str,
) -> BTreeMap<String, T> {
    fields
        .get(source)
        .map(|v| (target.to_owned(), v.clone()))
        .into_iter()
        .collect()
}

pub fn overlay<T: Clone>(
    left: &BTreeMap<String, T>,
    right: &BTreeMap<String, T>,
) -> BTreeMap<String, T> {
    let mut fields = left.clone();
    fields.extend(
        right
            .iter()
            .map(|(key, value)| (key.clone(), value.clone())),
    );
    fields
}

// Shared by conversion and execution after the checked arithmetic library
// passes its constructor equations. Never iterate over a BigUint's value.
pub fn calculate(op: &str, a: &BigUint, b: &BigUint) -> Option<BigUint> {
    Some(match op {
        "+" => a + b,
        "-" => {
            if a > b {
                a - b
            } else {
                BigUint::default()
            }
        }
        "*" => a * b,
        _ => return None,
    })
}

// The first group consumes left + 1 units, each later group n. This also
// covers intermediate states, not just divide's initial countdown of n - 1.
pub fn quotient(x: &BigUint, n: &BigUint, left: &BigUint) -> Option<BigUint> {
    if *n == BigUint::default() {
        return None;
    }
    let first = left + 1u8;
    Some(if &first == n {
        x / n
    } else if x < &first {
        BigUint::default()
    } else {
        (x - first) / n + 1u8
    })
}

pub const LIST_COMPARE: &str = "#cmp.pairs";

// Recognize the checked two-list recursion before substituting the compact
// loop. Names alone do not justify a shortcut. A different implementation
// falls back to ordinary evaluation and conversion.
pub fn list_comparison<P: Phase>(body: &Term<P>) -> bool {
    fn c<P: Phase>(n: &str) -> Term<P> {
        Const(n.into())
    }
    fn pair<P: Phase>(body: &Term<P>) -> Option<(Term<P>, Term<P>, &Term<P>)> {
        let Lam(i, x, rest) = body else { return None };
        let Lam(j, xs, body) = &**rest else {
            return None;
        };
        Some((Local(*i, x.clone()), Local(*j, xs.clone()), body))
    }
    type Branches<'a, P> = (&'a Term<P>, Term<P>, Term<P>, &'a Term<P>);
    fn branches<'a, P: Phase>(body: &'a Term<P>, a: &Term<P>) -> Option<Branches<'a, P>> {
        let ("recList", [element, Lam(_, _, result), nil, cons]) = body.named() else {
            return None;
        };
        let (head, tail, step) = pair(cons)?;
        let Lam(_, _, step) = step else { return None };
        (element == a && **result == c("Bool")).then_some((nil, head, tail, step))
    }
    fn recognize<P: Phase>(body: &Term<P>) -> Option<bool> {
        let (a, eq, body) = pair(body)?;
        let ("recList", [element, Lam(_, _, motive), nil, cons]) = body.named() else {
            return None;
        };
        let Pi(crate::Mode::Explicit, _, _, second, result) = &**motive else {
            return None;
        };
        if element != &a || **second != c("List").app(a.clone()) || **result != c("Bool") {
            return None;
        }
        let (empty, _, _, different) = branches(nil, &a)?;
        let (x, _, step) = pair(cons)?;
        let Lam(i, name, rest) = step else {
            return None;
        };
        let (short, y, ys, step) = branches(rest, &a)?;
        let (Ann(test, _), [check]) = step.split() else {
            return None;
        };
        let ("recBool", [Lam(_, _, result), again, stop]) = test.named() else {
            return None;
        };
        Some(
            **result == c("Bool")
                && *empty == c("True")
                && *different == c("False")
                && *short == c("False")
                && *stop == c("False")
                && *check == eq.clone().app(x).app(y)
                && *again == Local(*i, name.clone()).app(ys),
        )
    }
    recognize(body) == Some(true)
}

// For the exact constant callback in the length pass, no element can
// affect the answer. Otherwise visit the common prefix before deciding
// from the lengths: a neutral element or evaluation error must propagate.
pub fn compare_pairs<T, E, P: Phase>(
    left: impl ExactSizeIterator<Item = T>,
    right: impl ExactSizeIterator<Item = T>,
    comparator: Option<&Term<P>>,
    mut compare: impl FnMut(T, T) -> Result<bool, E>,
) -> Result<bool, E> {
    let equal_length = left.len() == right.len();
    if let Some(Lam(_, _, rest)) = comparator
        && let Lam(_, _, body) = &**rest
        && matches!(&**body, Const(n) if n == "True")
    {
        return Ok(equal_length);
    }
    for (x, y) in left.zip(right) {
        if !compare(x, y)? {
            return Ok(false);
        }
    }
    Ok(equal_length)
}
