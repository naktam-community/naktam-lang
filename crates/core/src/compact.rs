pub const ZERO: &str = "NatZero";
pub const SUCC: &str = "NatSucc";
pub const NIL: &str = "ListNil";
pub const CONS: &str = "ListCons";
pub const QUOTIENT: &str = "#nat.quotient";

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
pub const SAME_LENGTH: &str = "#cmp.sameLength";

pub fn list_operation(name: &str) -> bool {
    matches!(name, LIST_COMPARE | SAME_LENGTH)
}

// The worker always visits the common prefix before deciding by length:
// a neutral comparison or evaluation error must propagate.
pub fn compare_pairs<T, E>(
    left: impl ExactSizeIterator<Item = T>,
    right: impl ExactSizeIterator<Item = T>,
    mut compare: impl FnMut(T, T) -> Result<bool, E>,
) -> Result<bool, E> {
    let equal_length = left.len() == right.len();
    for (x, y) in left.zip(right) {
        if !compare(x, y)? {
            return Ok(false);
        }
    }
    Ok(equal_length)
}
