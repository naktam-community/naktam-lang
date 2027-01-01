//! Internal terms use fresh binder identities, never textual substitution. Applications
//! include inferred arguments; surface syntax and source ranges are kept separately.
mod spine;
use crate::{Mode, Pattern};
use num_bigint::BigUint;
pub use spine::Spine;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

pub type Id = u32;
pub type Fields = BTreeMap<String, Term>;

/// The final phase has no inhabitants for any elaboration-only payload.
/// Keep one definition of the recursive spine, binders and traversals.
pub trait Phase: Clone + fmt::Debug + Eq {
    type Binder: Copy + fmt::Debug + Eq;
    type Hole: fmt::Display + Clone + fmt::Debug + Eq;
    type Match: Clone + fmt::Debug + Eq;
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Draft {}
impl Phase for Draft {
    type Binder = Id;
    type Hole = Id;
    type Match = ();
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Final {}
impl Phase for Final {
    type Binder = Binder;
    type Hole = std::convert::Infallible;
    type Match = std::convert::Infallible;
}
pub type Code = Term<Final>;

/// Only executable lambdas carry usage information. Bit zero describes this
/// binder; higher bits describe consecutive lambdas in its body. Unknown or
/// out-of-range positions always require the argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binder {
    pub id: Id,
    unused: u8,
}
impl Binder {
    pub fn discards(self, position: u32) -> bool {
        self.unused
            .checked_shr(position)
            .is_some_and(|bits| bits & 1 != 0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term<P: Phase = Draft> {
    Const(String),
    Local(Id, String),
    Meta(P::Hole),
    Pi(Mode, Id, String, Box<Self>, Box<Self>),
    Lam(P::Binder, String, Box<Self>),
    App(Arc<Self>, Spine<Self>),
    /// A checked type ascription at a synthesis boundary (value, type).
    Ann(Box<Self>, Box<Self>),
    /// A single proof derivation to be checked against the expected type.
    Certificate(P::Hole),
    Case(P::Match, Vec<(Pattern, Self)>),
    Nat(BigUint),
    Text(String),
    List(Vec<Self>),
}
use Term::*;

/// Postfix view of the logical core (see formal/Naktam/Canonical.lean).
/// Binder names and IDs disappear. Applications are binary. An extension
/// is a boundary marker, never a logical opcode or an implicit erasure.
#[derive(Debug, PartialEq, Eq)]
pub enum Op<'a> {
    Global(&'a str),
    Bound(usize),
    Literal(&'a BigUint),
    Lam,
    Pi(&'a Mode),
    App,
    Ann,
    Equality,
    Transport,
    Extension,
}

pub fn c(name: &str) -> Term {
    Const(name.into())
}
pub fn call(name: &str, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(c(name), Term::app)
}
pub fn arrow(domain: Term, range: Term) -> Term {
    Pi(
        Mode::Explicit,
        0,
        String::new(),
        Box::new(domain),
        Box::new(range),
    )
}
impl Term {
    pub fn annotated(self, ty: Term) -> Term {
        Ann(Box::new(self), Box::new(ty))
    }
    /// Recognize the saturated private rule for wrapper layouts and export.
    /// Conversion additionally requires matching endpoints.
    pub fn substitution_payload(&self) -> Option<&Self> {
        match self.named() {
            ("#subst", [_, _, _, _, _, _, payload]) => Some(payload),
            _ => None,
        }
    }
    /// Move a replayed tree across the execution boundary without copying
    /// strings or literals. Fail closed even if replay missed a residual.
    pub fn into_code(self) -> Result<Code, &'static str> {
        self.export(&mut BTreeSet::new())
    }
    // Collect occurrences while moving the tree. Isolate just this identity
    // across a binder, preserving uses in siblings and any shadowed scope.
    fn export_body(
        self,
        i: Id,
        used: &mut BTreeSet<Id>,
    ) -> Result<(Box<Code>, bool), &'static str> {
        let outer = used.remove(&i);
        let body = self.export(used)?;
        let unused = !used.remove(&i);
        if outer {
            used.insert(i);
        }
        Ok((Box::new(body), unused))
    }
    fn export(self, used: &mut BTreeSet<Id>) -> Result<Code, &'static str> {
        let terms = |xs: Vec<Term>, used: &mut BTreeSet<Id>| {
            xs.into_iter()
                .map(|x| x.export(used))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match self {
            Meta(_) | Certificate(_) | Case(..) => return Err("residual elaboration term"),
            Const(n) => Const(n),
            Local(i, n) => {
                used.insert(i);
                Local(i, n)
            }
            Pi(m, i, n, a, b) => Pi(
                m,
                i,
                n,
                Box::new(a.export(used)?),
                b.export_body(i, used)?.0,
            ),
            Lam(i, n, b) => {
                // Erasure can expose a lambda. Only look ahead through
                // consecutive binders in the admitted tree.
                let consecutive = matches!(*b, Lam(..));
                let (body, unused) = b.export_body(i, used)?;
                let rest = match &*body {
                    Lam(next, ..) if consecutive => next.unused,
                    _ => 0,
                };
                let binder = Binder {
                    id: i,
                    unused: u8::from(unused) | (rest << 1),
                };
                Lam(binder, n, body)
            }
            App(_, mut xs) if self.substitution_payload().is_some() => {
                let payload = xs.pop().expect("saturated substitution");
                // Check for residuals and count uses even in erased operands.
                for operand in xs {
                    operand.export(used)?;
                }
                payload.export(used)?
            }
            App(mut f, mut xs) => {
                // A block is a spine of immediate applications. Keep each
                // argument outside its binder, restoring usage in reverse.
                // Leave the final lambda to the normal lookahead above.
                let mut frames = Vec::new();
                let mut tail = loop {
                    match Arc::unwrap_or_clone(f) {
                        Lam(i, name, body) if matches!(body.split(), (Lam(..), [_])) => {
                            frames.push((i, name, xs, used.remove(&i)));
                            let App(next, args) = *body else {
                                unreachable!()
                            };
                            (f, xs) = (next, args);
                        }
                        head => {
                            break App(
                                Arc::new(head.export(used)?),
                                terms(xs.into_vec(), used)?.into(),
                            );
                        }
                    }
                };
                for (id, name, args, outer) in frames.into_iter().rev() {
                    let unused = u8::from(!used.remove(&id));
                    if outer {
                        used.insert(id);
                    }
                    let f = Lam(Binder { id, unused }, name, Box::new(tail));
                    tail = App(Arc::new(f), terms(args.into_vec(), used)?.into());
                }
                tail
            }
            Ann(x, a) => Ann(Box::new(x.export(used)?), Box::new(a.export(used)?)),
            Nat(n) => Nat(n),
            Text(t) => Text(t),
            List(xs) => List(terms(xs, used)?),
        })
    }
    /// A product binds only in its range, not in its domain.
    pub fn free(&self, id: Id) -> bool {
        #[cfg(test)]
        canonical_tests::FREE_VISITS.set(canonical_tests::FREE_VISITS.get() + 1);
        match self {
            Local(i, _) => *i == id,
            Lam(i, _, b) => *i != id && b.free(id),
            Pi(_, i, _, a, b) => a.free(id) || (*i != id && b.free(id)),
            // The head is outside the summary. Presence alone cannot
            // distinguish a collision or a shadowed occurrence from a use.
            App(f, xs) => f.free(id) || (xs.may_contain(id) && xs.iter().any(|x| x.free(id))),
            _ => {
                let mut found = false;
                self.children(|x| found = found || x.free(id));
                found
            }
        }
    }
    pub fn map_children(&self, mut f: impl FnMut(&Self) -> Self) -> Self {
        match self {
            Pi(m, i, n, a, b) => Pi(m.clone(), *i, n.clone(), Box::new(f(a)), Box::new(f(b))),
            Lam(i, n, b) => Lam(*i, n.clone(), Box::new(f(b))),
            Ann(x, ty) => Ann(Box::new(f(x)), Box::new(f(ty))),
            App(g, xs) => {
                let head = f(g);
                match head {
                    App(h, mut args) => {
                        args.extend(xs.iter().map(f));
                        App(h, args)
                    }
                    _ if xs.is_empty() => head,
                    _ => App(Arc::new(head), xs.iter().map(f).collect()),
                }
            }
            Case(_, arms) => Case((), arms.iter().map(|(p, b)| (p.clone(), f(b))).collect()),
            List(xs) => List(xs.iter().map(f).collect()),
            x => x.clone(),
        }
    }
}
impl<P: Phase> Term<P> {
    pub fn app(self, x: Self) -> Self {
        match self {
            App(f, mut xs) => {
                xs.push(x);
                App(f, xs)
            }
            f => App(Arc::new(f), vec![x].into()),
        }
    }
    pub fn split(&self) -> (&Self, &[Self]) {
        match self {
            App(f, xs) => (f, xs),
            _ => (self, &[]),
        }
    }
    pub fn named(&self) -> (&str, &[Self]) {
        let (head, xs) = self.split();
        if let Const(n) = head {
            (n, xs)
        } else {
            ("", xs)
        }
    }
    // Recognize the checked compatibility spelling before normalization and
    // the exact private family application afterwards. Not a conversion rule.
    pub fn is_artifact(&self) -> bool {
        matches!(self, Const(n) if n == "Store")
            || matches!(self.named(), ("#identity.Handle", [Const(kind)]) if kind == "#identity.Artifact")
    }
    pub fn is_producer(&self) -> bool {
        matches!(self, Const(n) if n == "Drv")
            || matches!(self.named(), ("#identity.Handle", [Const(kind)]) if kind == "#identity.Producer")
    }
    /// Inspect the payload of a normalized checked product, not its index.
    pub fn product_field(&self, key: &str) -> Option<&Self> {
        match self.named() {
            ("#product.Cell" | "#product.Fact", [Text(k), ty, rest]) => {
                if key == k {
                    Some(ty)
                } else {
                    rest.product_field(key)
                }
            }
            ("#product.Fork", [left, right]) => {
                left.product_field(key).or_else(|| right.product_field(key))
            }
            _ => None,
        }
    }
    /// Display a concrete row value in payload order. Don't guess labels for
    /// an open tail or a computed row, or use the index in place of the cells.
    pub fn product_values(&self) -> Option<Vec<(&str, &Self)>> {
        let ("#product.Wrap", [List(keys), _, payload]) = self.named() else {
            return None;
        };
        let mut fields = Vec::with_capacity(keys.len());
        let mut pending = vec![payload];
        while let Some(cell) = pending.pop() {
            match cell.named() {
                ("#product.Nil", []) => (),
                ("#product.Join", [_, _, left, right]) => pending.extend([right, left]),
                ("#product.Cons" | "#product.Prove", [label @ Text(k), _, _, value, tail])
                    if keys.get(fields.len()) == Some(label) =>
                {
                    fields.push((k.as_str(), value));
                    pending.push(tail);
                }
                _ => return None,
            }
        }
        (fields.len() == keys.len()).then_some(fields)
    }
    pub fn children<'a>(&'a self, mut f: impl FnMut(&'a Self)) {
        match self {
            Pi(_, _, _, a, b) | Ann(a, b) => {
                f(a);
                f(b)
            }
            Lam(_, _, b) => f(b),
            App(g, xs) => {
                f(g);
                xs.iter().for_each(f)
            }
            Case(_, arms) => arms.iter().for_each(|(_, b)| f(b)),
            List(xs) => xs.iter().for_each(f),
            _ => (),
        }
    }
    pub fn any(&self, p: &impl Fn(&Self) -> bool) -> bool {
        let mut found = p(self);
        self.children(|x| found = found || x.any(p));
        found
    }
    pub fn references_global(&self, name: &str) -> bool {
        self.any(&|t| matches!(t, Const(n) if n == name))
    }
}
impl Term {
    /// All free locals must have been introduced before `limit`. At a module
    /// boundary no free locals are allowed, so the limit is zero.
    pub fn scoped(&self, limit: Id) -> bool {
        self.walk(&mut vec![], &[], Some(limit), &mut |_| ())
            .is_some()
    }
    /// Validate the original tree before opening binders or flattening spines.
    /// No term allocation or serialization is required for replay.
    pub fn closed(&self) -> bool {
        self.walk(&mut vec![], &[], None, &mut |_| ()).is_some()
    }
    /// Validate closure and detect a global occurrence in one structural pass.
    /// This is equivalent to `closed().then(|| references_global(name))`, but
    /// avoids walking a well-formed term twice when both facts are needed.
    pub fn closed_references_global(&self, name: &str) -> Option<bool> {
        let mut found = false;
        self.walk(&mut vec![], &[], None, &mut |op| {
            // Saturated primitives emit a logical opcode instead of their
            // head constant. The structural query still sees that constant.
            found |= match op {
                Op::Global(global) => global == name,
                Op::Equality => name == "=",
                Op::Transport => name == "#subst",
                _ => false,
            };
        })?;
        Some(found)
    }

    /// Project onto the logical fragment, with external slots oldest first.
    /// An external ID may be shadowed (e.g. during substitution); two actual
    /// binders on one path must still have distinct nonzero identities.
    pub fn canonical(&self, slots: &[Id]) -> Option<Vec<Op<'_>>> {
        let mut ops = Vec::new();
        self.walk(&mut vec![], slots, None, &mut |op| ops.push(op))?;
        (!ops.contains(&Op::Extension)).then_some(ops)
    }
    // Some(limit) is the less restrictive elaboration scope check. Never
    // export that stream: it can include free variables and metavariables.
    fn walk<'a>(
        &'a self,
        bound: &mut Vec<Id>,
        slots: &[Id],
        limit: Option<Id>,
        emit: &mut impl FnMut(Op<'a>),
    ) -> Option<()> {
        match self {
            Local(i, _) => {
                if *i == 0 {
                    return None;
                }
                if !limit.is_some_and(|l| *i < l) {
                    emit(Op::Bound(
                        bound
                            .iter()
                            .rev()
                            .chain(slots.iter().rev())
                            .position(|j| i == j)?,
                    ));
                }
            }
            Meta(_) | Lam(0, ..) if limit.is_none() => return None,
            Lam(i, _, b) | Pi(_, i, _, _, b) => {
                if limit.is_none() && *i != 0 && bound.contains(i) {
                    return None;
                }
                if let Pi(_, _, _, a, _) = self {
                    a.walk(bound, slots, limit, emit)?;
                }
                bound.push(*i);
                b.walk(bound, slots, limit, emit)?;
                bound.pop();
                emit(if let Pi(m, ..) = self {
                    Op::Pi(m)
                } else {
                    Op::Lam
                });
            }
            App(f, xs) => {
                if limit.is_none() && (xs.is_empty() || matches!(**f, App(..))) {
                    return None;
                }
                let primitive = match self.named() {
                    ("=", [_, _, _]) => Some(Op::Equality),
                    ("#subst", [_, _, _, _, _, _, _]) => Some(Op::Transport),
                    _ => None,
                };
                if primitive.is_none() {
                    f.walk(bound, slots, limit, emit)?;
                }
                for x in xs {
                    x.walk(bound, slots, limit, emit)?;
                    if primitive.is_none() {
                        emit(Op::App);
                    }
                }
                if let Some(op) = primitive {
                    emit(op);
                }
            }
            Ann(x, a) => {
                x.walk(bound, slots, limit, emit)?;
                a.walk(bound, slots, limit, emit)?;
                emit(Op::Ann);
            }
            Const(n) => emit(Op::Global(n)),
            Nat(n) => emit(Op::Literal(n)),
            _ => {
                emit(Op::Extension);
                let mut ok = Some(());
                self.children(|x| {
                    if ok.is_some() {
                        ok = x.walk(bound, slots, limit, emit);
                    }
                });
                ok?;
            }
        }
        Some(())
    }
    pub fn metas(&self) -> bool {
        match self {
            Meta(_) => true,
            App(f, xs) => f.metas() || xs.metas(),
            Lam(_, _, b) => b.metas(),
            Pi(_, _, _, a, b) | Ann(a, b) => a.metas() || b.metas(),
            List(xs) => xs.iter().any(Self::metas),
            Case(_, arms) => arms.iter().any(|(_, b)| b.metas()),
            Const(_) | Local(..) | Nat(_) | Text(_) | Certificate(_) => false,
        }
    }
}
impl<P: Phase> Term<P> {
    fn comparison(&self) -> Option<(&Self, &Self)> {
        match self.named() {
            ("#cmp.nat" | "#cmp.bool" | "#cmp.text", [x, y])
            | ("#cmp.maybe" | "#cmp.list", [_, _, x, y]) => Some((x, y)),
            _ => None,
        }
    }
}
impl<P: Phase> fmt::Display for Term<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Const(n) => write!(f, "{}", crate::surface_name(n)),
            Local(_, n) => write!(f, "{n}"),
            Meta(i) => write!(f, "?{i}"),
            Pi(m, _, n, a, b) => {
                match m {
                    Mode::Explicit if n.is_empty() => {
                        if matches!(**a, Pi(..)) {
                            write!(f, "({a})")?
                        } else {
                            write!(f, "{a}")?
                        }
                    }
                    Mode::Explicit => write!(f, "({n} : {a})")?,
                    Mode::Implicit => write!(f, "@{{{n} : {a}}}")?,
                    Mode::Evidence if n.is_empty() => write!(f, "?{{{a}}}")?,
                    Mode::Evidence => write!(f, "?{{{n} : {a}}}")?,
                }
                write!(f, " -> {b}")
            }
            Lam(_, n, b) => write!(f, "{n} => {b}"),
            Ann(x, _) => x.fmt(f),
            Certificate(_) => write!(f, "#proof"),
            App(..) if self.is_artifact() => write!(f, "Store"),
            App(..) if self.is_producer() => write!(f, "Drv"),
            App(g, xs) => {
                if let Some((x, y)) = self.comparison() {
                    return write!(f, "{x} == {y}");
                }
                if let ("#cmp.not", [t]) = self.named()
                    && let Some((x, y)) = t.comparison()
                {
                    return write!(f, "{x} != {y}");
                }
                match self.named() {
                    ("#map.get", [_, _, map, Text(k), _]) => return write!(f, "{map}.{k}"),
                    ("#map.lookup", [_, _, map, k]) => return write!(f, "{map}[{k}]"),
                    ("#map.probe", [_, _, map, Text(k), _, Lam(..), _]) => {
                        return write!(f, "{map}.{k}");
                    }
                    ("#map.probe", [_, _, map, k, _, _, _]) => return write!(f, "{map}[{k}]"),
                    ("#map.replace", [_, _, _, _, map, patch]) => {
                        return write!(f, "override {map} {patch}");
                    }
                    _ => (),
                }
                if let ("=", [_, a, b]) = self.named() {
                    return write!(f, "{a} = {b}");
                }
                if let ("divide", [a, b, _]) | (crate::compact::QUOTIENT, [a, b, _, _]) =
                    self.named()
                {
                    return write!(f, "{a} / {b}");
                }
                if let Const(op) = &**g
                    && let [a, b] = xs.as_slice()
                    && matches!(&**op, "+" | "-" | "*" | ">" | ">=" | "<" | "<=")
                {
                    return write!(f, "{a} {op} {b}");
                }
                let row = match self.named() {
                    ("#product.Wrap", _) => self.product_values().map(|fields| ("=", fields)),
                    ("#product.Row", [List(keys), payload]) => keys
                        .iter()
                        .map(|key| {
                            let Text(label) = key else { return None };
                            Some((label.as_str(), payload.product_field(label)?))
                        })
                        .collect::<Option<Vec<_>>>()
                        .map(|fields| (":", fields)),
                    _ => None,
                };
                if let Some((separator, fields)) = row {
                    // Stream field values so a bounded diagnostic writer
                    // can stop before expanding every nested product.
                    f.write_str("{ ")?;
                    for (i, (label, field)) in fields.into_iter().enumerate() {
                        if i != 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{label} {separator} {field}")?;
                    }
                    return f.write_str(" }");
                }
                // Surface pair operations infer the domain and family.
                let xs = match (&**g, xs.as_slice()) {
                    (Const(n), [_, _, args @ ..])
                        if n.starts_with("#sort.") && !n.ends_with(".Sigma") =>
                    {
                        args
                    }
                    _ => xs.as_slice(),
                };
                write!(f, "{g}")?;
                for x in xs {
                    if matches!(x, App(..) | Lam(..) | Pi(..))
                        && !x.is_producer()
                        && !x.is_artifact()
                    {
                        write!(f, " ({x})")?
                    } else {
                        write!(f, " {x}")?
                    }
                }
                Ok(())
            }
            Nat(n) => write!(f, "{n}"),
            Text(s) => write!(f, "{s:?}"),
            List(xs) => {
                f.write_str("[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{x}")?;
                }
                f.write_str("]")
            }
            Case(..) => write!(f, "<match>"),
        }
    }
}

#[cfg(test)]
mod canonical_tests {
    use super::*;

    thread_local! {
        pub(super) static FREE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    #[test]
    fn free_skips_arguments_known_not_to_contain_the_id() {
        let t = call("many", (0..96).map(|_| Local(7, "x".into())));
        let App(_, args) = &t else { unreachable!() };
        assert!(args.unchanged_by_subst(8));
        FREE_VISITS.set(0);
        assert!(!t.free(8));
        assert_eq!(FREE_VISITS.get(), 2, "only the application and head");
    }

    // Independent of the occurrence summaries, including on warm children.
    fn reference_free(t: &Term, id: Id) -> bool {
        match t {
            Local(i, _) => *i == id,
            Lam(i, _, b) => *i != id && reference_free(b, id),
            Pi(_, i, _, a, b) => reference_free(a, id) || (*i != id && reference_free(b, id)),
            _ => {
                let mut found = false;
                t.children(|x| found |= reference_free(x, id));
                found
            }
        }
    }

    fn compare_queries(t: &Term) {
        assert_eq!(t.metas(), t.any(&|x| matches!(x, Meta(_))), "{t:?}");
        for id in [0, 1, 2, 7, 7 + usize::BITS - 1, Id::MAX] {
            assert_eq!(t.free(id), reference_free(t, id), "{t:?} id={id}");
        }
    }

    #[test]
    fn occurrence_queries_match_full_walks_before_and_after_sharing() {
        let x = Local(7, "x".into());
        let shadow = Lam(7, "other".into(), Box::new(x.clone()));
        let product = |a, b| Pi(Mode::Explicit, 7, "x".into(), Box::new(a), Box::new(b));
        let empty = App(Arc::new(Meta(0)), vec![].into());
        let nested = App(Arc::new(c("f").app(x.clone())), vec![Meta(1)].into());
        for arg in [
            shadow,
            product(x.clone(), Meta(7)),
            product(c("T"), x.clone()),
            Local(7 + usize::BITS - 1, "x".into()),
            Local(Id::MAX, "large".into()),
            Certificate(7),
            List(vec![x.clone().annotated(Meta(7))]),
            Case(
                (),
                vec![(Pattern::variable("x".into(), 0..1), Meta(1).app(x.clone()))],
            ),
            empty,
            nested,
            List(
                (0..130)
                    .map(|_| c("_"))
                    .chain([x.clone(), Meta(2)])
                    .collect(),
            ),
        ] {
            let app = c("outer").app(c("inner").app(arg));
            compare_queries(&app);
            let App(_, xs) = &app else { unreachable!() };
            let _ = xs.unchanged_by_subst(2);
            compare_queries(&app);
            // Neither a detached head nor an outer binder is summarized.
            for head in [x.clone(), Local(0, "zero".into()), Meta(7), Certificate(7)] {
                let t = App(Arc::new(head), xs.clone());
                compare_queries(&t);
                compare_queries(&Lam(7, "x".into(), Box::new(t)));
            }
        }
    }

    #[test]
    fn application_head_shares_across_clones_and_extension() {
        let t = Local(17, "original".into()).app(c("x"));
        let copy = t.clone();
        let extended = copy.clone().app(c("y"));
        assert!(std::ptr::eq(t.split().0, copy.split().0));
        assert!(std::ptr::eq(t.split().0, extended.split().0));
        assert_eq!(t, Local(17, "original".into()).app(c("x")));
        assert_ne!(t, extended);
        let code = t.clone().into_code().unwrap();
        let exported = code.clone();
        assert!(std::ptr::eq(code.split().0, exported.split().0));
        assert_eq!(copy.into_code().unwrap(), code);
    }

    #[test]
    fn editing_a_shared_head_leaves_arguments_and_other_owners_intact() {
        let original = c("f").app(c("a"));
        let mut changed = original.clone();
        let App(head, args) = &mut changed else {
            unreachable!()
        };
        assert!(args.unchanged_by_subst(8));
        *Arc::make_mut(head) = Local(8, "f".into());
        assert!(changed.free(8));
        assert!(!original.free(8));
        assert!(std::ptr::eq(original.split().1, changed.split().1));
        let App(head, _) = &mut changed else {
            unreachable!()
        };
        *Arc::make_mut(head) = Meta(8);
        assert!(changed.metas());
        assert!(changed.into_code().is_err());
        assert!(!original.metas());
        let code = original.into_code().unwrap();
        let mut other = code.clone();
        let App(head, _) = &mut other else {
            unreachable!()
        };
        *Arc::make_mut(head) = Const("g".into());
        assert_eq!(code.named().0, "f");
        assert_ne!(code, other);
    }

    #[test]
    fn application_clones_share_until_the_first_write_at_each_level() {
        let proof = call("proof", [c("x"), c("y")]);
        let original = call("use", [proof.clone(), proof]);
        let mut changed = original.clone();
        let first = |t: &Term| t.split().1.as_ptr();
        assert_eq!(first(&original), first(&changed));
        let App(_, args) = &mut changed else {
            unreachable!()
        };
        let App(_, nested) = &mut args[0] else {
            unreachable!()
        };
        nested[1] = c("wrong");
        assert_ne!(first(&original), first(&changed));
        assert_ne!(original, changed);
        let old = original.split().1;
        let new = changed.split().1;
        assert_eq!(first(&old[1]), first(&new[1]));
        assert_ne!(first(&old[0]), first(&new[0]));
        assert_eq!(old[0], old[1]);
        assert_eq!(old[0].split().1[1], c("y"));
        let extended = original.clone().app(c("extra"));
        assert_eq!(extended.split().1.len(), 3);
        assert_eq!(original.split().1.len(), 2);
        assert_eq!(original.clone().into_code(), original.into_code());
    }

    #[test]
    fn closed_global_scan_matches_the_two_independent_queries() {
        let terms = [
            c("Nat"),
            c("f").app(c("target")).app(Local(3, "x".into())),
            arrow(c("Type"), c("target")),
            Lam(
                4,
                "x".into(),
                Box::new(c("target").app(Local(4, "x".into()))),
            ),
            Lam(0, String::new(), Box::new(c("target"))),
            Local(0, String::new()),
            App(Arc::new(c("f").app(c("x"))), vec![c("target")].into()),
            c("outer").annotated(c("target")),
            call("=", [c("target"), c("x"), c("y")]),
            call("#subst", vec![c("x"); 7]),
            call("#subst", vec![c("target"); 6]),
            List(vec![c("target"), Local(3, "unbound".into())]),
            Case(
                (),
                vec![(Pattern::variable("target".into(), 0..0), c("safe"))],
            ),
        ];
        for term in terms {
            for name in ["target", "=", "#subst", "absent"] {
                let together = term.closed_references_global(name);
                let separate = term.closed().then(|| term.references_global(name));
                assert_eq!(together, separate, "term={term:?}, name={name}");
            }
        }
    }

    #[test]
    fn row_display_requires_matching_literal_labels_and_a_closed_spine() {
        let row = |key: &str, tail| {
            let label = Text("valid".into());
            let layout = call("#product.Fact", [label.clone(), c("P"), c("#product.End")]);
            let cell = call(
                "#product.Prove",
                [label, c("P"), c("#product.End"), c("h"), tail],
            );
            call(
                "#product.Wrap",
                [List(vec![Text(key.into())]), layout, cell],
            )
        };
        assert_eq!(row("valid", c("#product.Nil")).to_string(), "{ valid = h }");
        for term in [row("wrong", c("#product.Nil")), row("valid", c("tail"))] {
            assert!(term.to_string().starts_with("#product.Wrap"));
        }
    }

    #[test]
    fn executable_export_rejects_nested_drafts_even_inside_erased_types() {
        for residual in [Meta(1), Certificate(2), Case((), vec![])] {
            let term = c("x").annotated(arrow(c("Nat"), List(vec![residual])));
            assert!(term.into_code().is_err());
        }
    }

    #[test]
    fn substitution_export_visits_every_operand_before_erasure() {
        for slot in 0..7 {
            for residual in [Meta(1), Certificate(2), Case((), vec![])] {
                let mut args = vec![c("Nat"); 7];
                args[slot] = c("x").annotated(List(vec![residual]));
                assert!(call("#subst", args).into_code().is_err(), "slot {slot}");
            }
        }
    }

    #[test]
    fn substitution_export_preserves_usage_and_lambda_boundaries() {
        let lam = |i, b| Lam(i, String::new(), Box::new(b));
        let mut args = vec![c("Nat"); 6];
        args[5] = Local(1, "witness".into());
        let body = call("#subst", args).app(lam(2, Nat(7u8.into())));
        let Lam(outer, _, payload) = lam(1, body).into_code().unwrap() else {
            panic!()
        };
        assert!(!outer.discards(0)); // used only in the erased witness
        assert!(!outer.discards(1)); // substitution interrupted the chain
        let Lam(inner, _, value) = *payload else {
            panic!()
        };
        assert!(inner.discards(0));
        assert_eq!(*value, Nat(7u8.into()));
    }

    #[test]
    fn block_export_keeps_arguments_outside_their_binders() {
        let lam = |i, b| Lam(i, String::new(), Box::new(b));
        let x = Local(1, "x".into());
        let tail = lam(2, lam(3, c("True"))).app(x.clone());
        let block = lam(1, tail).app(x);
        let Lam(outer, _, body) = lam(1, block).into_code().unwrap() else {
            panic!()
        };
        assert!(!outer.discards(0)); // only used by the outer RHS
        let (Lam(first, _, tail), [_]) = body.split() else {
            panic!()
        };
        assert!(!first.discards(0)); // only used by the inner RHS
        assert!(!first.discards(1)); // application interrupts lookahead
        let (Lam(last, ..), [_]) = tail.split() else {
            panic!()
        };
        assert!(last.discards(0) && last.discards(1));
    }

    #[test]
    fn exported_usage_respects_scopes_and_product_fields() {
        let lam = |b| Lam(1, "x".into(), Box::new(b));
        let pi = |a, b| Pi(Mode::Explicit, 1, "x".into(), Box::new(a), Box::new(b));
        let x = Local(1, "x".into());
        for body in [
            lam(x.clone()),
            pi(c("Nat"), x.clone()),
            pi(x.clone(), c("Nat")),
            List(vec![x.clone(), lam(c("Nat"))]),
            List(vec![lam(x.clone()), lam(c("Nat"))]),
            call(
                "#product.Cons",
                [
                    Text("k".into()),
                    c("Nat"),
                    c("#product.End"),
                    x.clone(),
                    c("#product.Nil"),
                ],
            ),
            c("Nat").annotated(call(
                "#product.Cell",
                [Text("k".into()), x, c("#product.End")],
            )),
        ] {
            let unused = !body.free(1);
            let Lam(binder, ..) = lam(body).into_code().unwrap() else {
                panic!()
            };
            assert_eq!(binder.discards(0), unused);
        }
    }

    #[test]
    fn usage_lookahead_is_bounded_but_restarts_at_each_lambda() {
        let chain = (1..=9).fold(c("Nat"), |b, i| Lam(i, String::new(), Box::new(b)));
        let Lam(first, _, body) = chain.into_code().unwrap() else {
            panic!()
        };
        assert!(first.discards(7));
        assert!(!first.discards(8));
        assert!(!first.discards(u32::MAX));
        let Lam(second, ..) = *body else { panic!() };
        assert!(second.discards(7));
    }

    #[test]
    fn slots_ignore_names_but_count_anonymous_arrows() {
        let family = |i, name: &str| {
            let x = Local(i, name.into());
            Lam(
                i,
                name.into(),
                Box::new(arrow(x.clone(), arrow(x.clone(), x))),
            )
        };
        let a = family(1, "a");
        let b = family(81, "b");
        assert_eq!(a.canonical(&[]), b.canonical(&[]));
        assert_eq!(
            a.canonical(&[]).unwrap(),
            [
                Op::Bound(0),
                Op::Bound(1),
                Op::Bound(2),
                Op::Pi(&Mode::Explicit),
                Op::Pi(&Mode::Explicit),
                Op::Lam,
            ]
        );
    }

    #[test]
    fn projection_never_repairs_malformed_core_or_erases_extensions() {
        let lam = |i, t| Lam(i, String::new(), Box::new(t));
        let x = Local(1, "x".into());
        for bad in [
            x.clone(),
            Meta(1),
            lam(0, c("Nat")),
            lam(1, lam(1, x.clone())),
            arrow(c("Nat"), Local(0, String::new())),
            App(Arc::new(c("Nat")), vec![].into()),
            App(Arc::new(c("f").app(c("x"))), vec![c("y")].into()),
            List(vec![x]),
        ] {
            assert!(!bad.closed());
            assert_eq!(bad.canonical(&[]), None);
        }
        let extended = lam(1, Certificate(1));
        assert!(extended.closed());
        assert_eq!(extended.canonical(&[]), None);
    }
}
