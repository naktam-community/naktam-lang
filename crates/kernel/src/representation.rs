//! Trusted representation reductions for both conversion passes. Only the
//! normalizer may spend reduction fuel, open binders or compare endpoints.
//! This module sees declaration state, not the elaborator or kernel checker.
use super::*;
use naktam_core::compact;
use std::borrow::Cow;

pub(super) enum Action<'a> {
    Value(Term),
    Step(Term),
    Neutral,
    Unfold(&'a Term),
}

impl State {
    // Observe the key before lookup, including misses, demand prediction and
    // cache hits. This is distinct from actually spending fuel on unfolding.
    pub(super) fn lookup_body(&self, name: &str) -> Option<&Term> {
        session::observe(name);
        #[cfg(feature = "test-support")]
        testing::read_body(name);
        self.defs.get(name)
    }

    // Compact operations use their own dispatcher, not ordinary delta.
    pub(super) fn transparent_body(&self, name: &str) -> Option<&Term> {
        let body = self.lookup_body(name)?;
        (name != compact::ZERO
            && self.integer(name).is_none()
            && !self.list_operations.contains_key(name))
        .then_some(body)
    }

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
        let body = self.transparent_body(name)?;
        if !matches!(body, App(..) | Const(_)) {
            #[cfg(feature = "test-support")]
            testing::unfolded(name);
            return Some(reduce(body));
        }
        if let Some(list) = cache.borrow().get(name) {
            return Some(list.clone());
        }
        #[cfg(feature = "test-support")]
        testing::unfolded(name);
        let value = reduce(body);
        if matches!(&value, List(xs) if xs.iter().all(|x| matches!(x, Text(_)))) {
            cache.borrow_mut().insert(name.to_owned(), value.clone());
        }
        Some(value)
    }

    pub(super) fn representation(
        &self,
        name: &str,
        args: &mut [Term],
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
            && let Some(body) = self.lookup_body(name)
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

    fn primitive_step(&self, op: &str, args: &mut [Term]) -> Option<Term> {
        use interface::Primitive::*;
        if let Some(slots) = self.host_layouts.get(op) {
            if args.len() != slots.len() {
                return None;
            }
            return Some(match (interface::primitive(op)?, &*args) {
                (Run(HostOp::HasPrefix), [Text(prefix), Text(value)]) => {
                    boolean(value.starts_with(prefix))
                }
                (Run(HostOp::Concat), [parts]) => Text(plain_strings(parts)?.concat()),
                _ => return None,
            });
        }
        // Only consume storage on a successful, saturated step. A neutral
        // result must leave the entire argument spine available to the caller.
        if op == compact::CONS
            && let [_, v, List(xs)] = args
        {
            #[cfg(feature = "test-support")]
            if testing::copying_lists() {
                return Some(List(std::iter::once(v.clone()).chain(xs.clone()).collect()));
            }
            let mut items = std::mem::take(xs);
            items.reserve_exact(1);
            // Neither consumed slot escapes this successful step. Move even
            // a compound head instead of cloning its entire subtree.
            items.insert(0, std::mem::replace(v, List(Vec::new())));
            return Some(List(items));
        }
        Some(match (op, &*args) {
            (compact::SUCC, [Nat(n)]) => Nat(n + 1u8),
            (compact::SUCC, [n]) if self.steps.is_some() => call("+", [n.clone(), Nat(1u8.into())]),
            (compact::NIL, [_]) => List(vec![]),
            _ => return None,
        })
    }

    pub(super) fn is_constructor(&self, v: &Term) -> bool {
        matches!(v, Nat(_) | List(_))
            || self.successor(v).is_some()
            || self.lookup_constructor(v.named().0).is_some()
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
                self.lookup_constructor(name)
                    .is_some()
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
