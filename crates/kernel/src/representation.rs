//! Trusted representation reductions for both conversion passes. Only the
//! normalizer may spend reduction fuel, open binders or compare endpoints.
//! This module sees declaration state, not the elaborator or kernel checker.
use super::*;
use naktam_core::{compact, term::Fields};
use std::borrow::Cow;

pub(super) enum Action<'a> {
    Value(Term),
    Step(Term),
    Neutral,
    Unfold(&'a Term),
}

impl State {
    // Delay compact operations until their arguments are available. Cache
    // only closed globals reduced to literal manifests, never open tails.
    pub(super) fn unfold_global(
        &self,
        name: &str,
        cache: &RefCell<BTreeMap<String, Term>>,
        mut reduce: impl FnMut(&Term) -> Term,
    ) -> Option<Term> {
        if name == compact::ZERO {
            return Some(Nat(0u8.into()));
        }
        if self.integer(name).is_some() || self.list_operations.contains_key(name) {
            return None;
        }
        let body = self.defs.get(name)?;
        if !matches!(body, App(..) | Const(_)) {
            return Some(reduce(body));
        }
        if let Some(list) = cache.borrow().get(name) {
            return Some(list.clone());
        }
        let value = reduce(body);
        if matches!(&value, List(xs) if xs.iter().all(|x| matches!(x, Text(_)))) {
            cache.borrow_mut().insert(name.to_owned(), value.clone());
        }
        Some(value)
    }

    pub(super) fn representation(
        &self,
        name: &str,
        args: &[Term],
        mut element: impl FnMut(&Term) -> Term,
    ) -> Action<'_> {
        if let Some(contract) = self.integer(name) {
            if let Some(value) = contract.literal(args) {
                return Action::Value(Nat(value));
            }
            return contract
                .open_step(self, args)
                .map_or(Action::Neutral, Action::Step);
        }
        if let Some(op) = self.list_operations.get(name)
            && let Some(body) = self.defs.get(name)
        {
            use compact::ListCall;
            let result = op.apply(
                args,
                |v| match v {
                    List(xs) => Some(xs.iter()),
                    _ => None,
                },
                |compare, x, y| {
                    let test = compare.clone().app(x.clone()).app(y.clone());
                    match element(&test).named() {
                        ("True", []) => Ok(true),
                        ("False", []) => Ok(false),
                        _ => Err(()),
                    }
                },
            );
            return match result {
                Ok(ListCall::Value(b)) => Action::Value(boolean(b)),
                Ok(ListCall::Partial | ListCall::Open) => Action::Unfold(body),
                Err(()) => Action::Neutral,
            };
        }
        self.primitive_step(name, args)
            .map_or(Action::Neutral, Action::Step)
    }

    fn primitive_step(&self, op: &str, args: &[Term]) -> Option<Term> {
        use interface::Primitive::*;
        if let Some(slots) = self.host_layouts.get(op) {
            if args.len() != slots.len() {
                return None;
            }
            return Some(match (interface::primitive(op)?, args) {
                (Run(HostOp::HasPrefix), [Text(prefix), Text(value)]) => {
                    boolean(value.starts_with(prefix))
                }
                (Run(HostOp::Concat), [parts]) => Text(plain_strings(parts)?.concat()),
                (Keys, [Row(fs)]) => List(fs.keys().cloned().map(Text).collect()),
                (Write, [base, patch, src, dst]) => write(base, patch, src, dst)?,
                (Run(HostOp::Transfer), [_, _, src, dst, Record(base), Record(patch)]) => Record(
                    compact::transfer(base, patch, plain_strings(src)?, plain_strings(dst)?),
                ),
                _ => return None,
            });
        }
        Some(match (op, args) {
            (compact::SUCC, [Nat(n)]) => Nat(n + 1u8),
            (compact::SUCC, [n]) if self.steps.is_some() => call("+", [n.clone(), Nat(1u8.into())]),
            (compact::NIL, [_]) => List(vec![]),
            (compact::CONS, [_, v, List(xs)]) => {
                List(std::iter::once(v.clone()).chain(xs.clone()).collect())
            }
            _ => return None,
        })
    }

    pub(super) fn is_constructor(&self, v: &Term) -> bool {
        matches!(v, Nat(_) | List(_))
            || self.successor(v).is_some()
            || self.constructors.contains_key(v.named().0)
    }
    // Expose just one constructor. Literal lists carry no type argument;
    // eliminators know it, and patterns skip the uniform parameter.
    pub fn constructor<'a>(
        &self,
        v: &'a Term,
        element: Option<&Term>,
    ) -> Option<(&'a str, Cow<'a, [Term]>)> {
        match v {
            Nat(n) if *n == Default::default() => Some((compact::ZERO, Cow::Borrowed(&[]))),
            Nat(n) => Some((compact::SUCC, Cow::Owned(vec![Nat(n - 1u8)]))),
            List(xs) => {
                let mut fields: Vec<_> = element.cloned().into_iter().collect();
                if let Some((x, tail)) = xs.split_first() {
                    fields.extend([x.clone(), List(tail.to_vec())]);
                    Some((compact::CONS, Cow::Owned(fields)))
                } else {
                    Some((compact::NIL, Cow::Owned(fields)))
                }
            }
            _ if let Some(x) = self.successor(v) => {
                Some((compact::SUCC, Cow::Borrowed(std::slice::from_ref(x))))
            }
            _ => {
                let (name, args) = v.named();
                self.constructors
                    .contains_key(name)
                    .then_some((name, Cow::Borrowed(args)))
            }
        }
    }
    fn successor<'a>(&self, v: &'a Term) -> Option<&'a Term> {
        let (x, k) = self.offset(v)?;
        (*k == 1u8.into()).then_some(x)
    }
}

fn boolean(b: bool) -> Term {
    c(if b { "True" } else { "False" })
}

fn plain_strings(t: &Term) -> Option<Vec<&str>> {
    let List(xs) = t else { return None };
    xs.iter()
        .map(|x| match x {
            Text(k) => Some(k.as_str()),
            _ => None,
        })
        .collect()
}

fn write(base: &Term, patch: &Term, src: &Term, dst: &Term) -> Option<Term> {
    let Row(fs) = base else { return None };
    let (sources, targets) = (plain_strings(src)?, plain_strings(dst)?);
    if let Row(fields) = patch {
        return Some(Row(compact::transfer(fs, fields, sources, targets)));
    }
    // For a single read, skip known writes to unrelated labels. Unknown
    // labels or schemas never justify absence. Stop at the latest binding.
    let ([source], [target]) = (sources.as_slice(), targets.as_slice()) else {
        return None;
    };
    let mut row = patch;
    while let ("#row.write", [rest, Row(fields), from, to]) = row.named()
        && let (Some(from), Some(to)) = (plain_strings(from), plain_strings(to))
    {
        let written = compact::transfer(&Fields::new(), fields, from, to);
        if written.contains_key(*source) {
            return Some(Row(compact::transfer(fs, &written, [*source], [*target])));
        }
        row = rest;
    }
    (row != patch).then(|| {
        call(
            "#row.write",
            [base.clone(), row.clone(), src.clone(), dst.clone()],
        )
    })
}
