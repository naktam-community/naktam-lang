pub const ZERO: &str = "NatZero";
pub const SUCC: &str = "NatSucc";
pub const NIL: &str = "ListNil";
pub const CONS: &str = "ListCons";
pub const QUOTIENT: &str = "#nat.quotient";

use num_bigint::BigUint;
use std::collections::BTreeMap;

// Schemas, record terms and runtime bindings must agree on field names,
// absence and shadowing. Copy bindings, never force their payloads.
pub fn transfer<'a, T: Clone>(
    base: &BTreeMap<String, T>,
    patch: &BTreeMap<String, T>,
    sources: impl IntoIterator<Item = &'a str>,
    targets: impl IntoIterator<Item = &'a str>,
) -> BTreeMap<String, T> {
    let mut fields = base.clone();
    for (src, dst) in sources.into_iter().zip(targets) {
        if let Some(value) = patch.get(src) {
            fields.insert(dst.to_owned(), value.clone());
        }
    }
    fields
}

/// Implementations available to bootstrap, not permission to reduce a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Integer {
    Add,
    Subtract,
    Multiply,
    Quotient,
}

impl Integer {
    pub const ALL: [Self; 4] = [Self::Add, Self::Subtract, Self::Multiply, Self::Quotient];

    pub fn name(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Quotient => QUOTIENT,
        }
    }

    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|op| op.name() == name)
    }

    pub fn arity(self) -> usize {
        match self {
            Self::Quotient => 4,
            _ => 2,
        }
    }

    /// Both consumers use the same saturation and literal projection.
    /// The quotient's proof is checked by replay, not read as a number.
    pub fn compute<T>(self, args: &[T], nat: impl Fn(&T) -> Option<&BigUint>) -> Option<BigUint> {
        match (self, args) {
            (Self::Add, [a, b]) => Some(nat(a)? + nat(b)?),
            (Self::Multiply, [a, b]) => Some(nat(a)? * nat(b)?),
            (Self::Subtract, [a, b]) => {
                let (a, b) = (nat(a)?, nat(b)?);
                Some(if a > b { a - b } else { BigUint::default() })
            }
            (Self::Quotient, [x, n, _, left]) => quotient(nat(x)?, nat(n)?, nat(left)?),
            _ => None,
        }
    }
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

/// A replayed two-list traversal. The library equations supply all four
/// terminal results; Rust implements only the left-to-right walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairPlan {
    pub both_empty: bool,
    pub left_empty: bool,
    pub right_empty: bool,
    pub mismatch: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListOp {
    Pairs(PairPlan),
    Lengths(PairPlan),
}

/// A partial call can collect more arguments. A saturated call on an open
/// spine can unfold in conversion, but is not an executable literal call.
/// An element failure is neither: it must propagate without retrying.
#[derive(Debug, PartialEq, Eq)]
pub enum ListCall {
    Partial,
    Open,
    Value(bool),
}

impl ListOp {
    pub fn apply<'a, T: 'a, I: ExactSizeIterator<Item = &'a T>, E>(
        self,
        args: &'a [T],
        list: impl Fn(&'a T) -> Option<I>,
        mut test: impl FnMut(&T, &T, &T) -> Result<bool, E>,
    ) -> Result<ListCall, E> {
        use ListCall::*;
        let (plan, cmp, operands) = match (self, args) {
            (Self::Lengths(plan), [_, rest @ ..]) => (plan, None, rest),
            (Self::Pairs(plan), [_, cmp, rest @ ..]) => (plan, Some(cmp), rest),
            _ => return Ok(Partial),
        };
        let [left, right] = operands else {
            return Ok(if operands.len() < 2 { Partial } else { Open });
        };
        let (Some(xs), Some(ys)) = (list(left), list(right)) else {
            return Ok(Open);
        };
        Ok(Value(match cmp {
            None => plan.finish(xs.len(), ys.len()),
            Some(f) => plan.compare(xs, ys, |x, y| test(f, x, y))?,
        }))
    }
}

impl PairPlan {
    fn finish(self, left: usize, right: usize) -> bool {
        match left.cmp(&right) {
            std::cmp::Ordering::Less => self.left_empty,
            std::cmp::Ordering::Equal => self.both_empty,
            std::cmp::Ordering::Greater => self.right_empty,
        }
    }

    // A neutral comparison or evaluation error must propagate even if
    // the remaining lengths already determine the terminal case.
    fn compare<T, E>(
        self,
        left: impl ExactSizeIterator<Item = T>,
        right: impl ExactSizeIterator<Item = T>,
        mut compare: impl FnMut(T, T) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let end = self.finish(left.len(), right.len());
        for (x, y) in left.zip(right) {
            if !compare(x, y)? {
                return Ok(self.mismatch);
            }
        }
        Ok(end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn list_calls_distinguish_open_spines_and_callback_errors_from_partial_calls() {
        let plan = PairPlan {
            both_empty: true,
            left_empty: false,
            right_empty: false,
            mismatch: false,
        };
        for (op, mut args) in [
            (ListOp::Lengths(plan), vec!["type", "list", "list"]),
            (ListOp::Pairs(plan), vec!["type", "test", "list", "list"]),
        ] {
            let apply = |args: &[&str]| {
                op.apply(
                    args,
                    |s| (*s == "list").then(|| ["element"].iter()),
                    |f, _, _| {
                        assert_eq!(*f, "test");
                        Err("blocked")
                    },
                )
            };
            let arity = args.len();
            for i in 0..arity {
                assert_eq!(apply(&args[..i]), Ok(ListCall::Partial));
            }
            match op {
                ListOp::Lengths(_) => assert_eq!(apply(&args), Ok(ListCall::Value(true))),
                ListOp::Pairs(_) => assert_eq!(apply(&args), Err("blocked")),
            }
            for i in arity - 2..arity {
                args[i] = "open";
                assert_eq!(apply(&args), Ok(ListCall::Open));
                args[i] = "list";
            }
        }
    }
}
