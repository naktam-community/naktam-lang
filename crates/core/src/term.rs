//! Internal terms use fresh binder identities, never textual substitution. Applications
//! include inferred arguments; surface syntax and source ranges are kept separately.
use crate::{Mode, Pattern};
use num_bigint::BigUint;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

pub type Id = u32;
pub type Fields<P = Draft> = BTreeMap<String, Term<P>>;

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
    App(Box<Self>, Vec<Self>),
    /// A checked type ascription at a synthesis boundary (value, type).
    Ann(Box<Self>, Box<Self>),
    /// A single proof derivation to be checked against the expected type.
    Certificate(P::Hole),
    Case(P::Match, Vec<(Pattern, Self)>),
    Nat(BigUint),
    Text(String),
    List(Vec<Self>),
    Row(Fields<P>),
    Record(Fields<P>),
    Proj(Box<Self>, String),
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
                .collect::<Result<_, _>>()
        };
        let fields = |fs: Fields, used: &mut BTreeSet<Id>| {
            fs.into_iter()
                .map(|(k, v)| Ok((k, v.export(used)?)))
                .collect::<Result<_, &'static str>>()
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
            App(f, xs) => App(Box::new(f.export(used)?), terms(xs, used)?),
            Ann(x, a) => Ann(Box::new(x.export(used)?), Box::new(a.export(used)?)),
            Nat(n) => Nat(n),
            Text(t) => Text(t),
            List(xs) => List(terms(xs, used)?),
            Row(fs) => Row(fields(fs, used)?),
            Record(fs) => Record(fields(fs, used)?),
            Proj(x, k) => Proj(Box::new(x.export(used)?), k),
        })
    }
    /// A product binds only in its range, not in its domain.
    pub fn free(&self, id: Id) -> bool {
        match self {
            Local(i, _) => *i == id,
            Lam(i, _, b) => *i != id && b.free(id),
            Pi(_, i, _, a, b) => a.free(id) || (*i != id && b.free(id)),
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
                    _ => App(Box::new(head), xs.iter().map(f).collect()),
                }
            }
            Case(_, arms) => Case((), arms.iter().map(|(p, b)| (p.clone(), f(b))).collect()),
            List(xs) => List(xs.iter().map(f).collect()),
            Record(fs) => Record(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect()),
            Row(fs) => Row(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect()),
            Proj(r, k) => Proj(Box::new(f(r)), k.clone()),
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
            f => App(Box::new(f), vec![x]),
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
    pub fn children<'a>(&'a self, mut f: impl FnMut(&'a Self)) {
        match self {
            Pi(_, _, _, a, b) | Ann(a, b) => {
                f(a);
                f(b)
            }
            Lam(_, _, b) | Proj(b, _) => f(b),
            App(g, xs) => {
                f(g);
                xs.iter().for_each(f)
            }
            Case(_, arms) => arms.iter().for_each(|(_, b)| f(b)),
            List(xs) => xs.iter().for_each(f),
            Record(fs) | Row(fs) => fs.values().for_each(f),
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
        self.any(&|x| matches!(x, Meta(_)))
    }
}
impl<P: Phase> Term<P> {
    fn selection(&self) -> Option<(&Self, &Self, &Self)> {
        match self.named() {
            ("#row.select", [s, src, dst]) => Some((s, src, dst)),
            ("#row.write", [Row(base), s, List(src), List(dst)]) if base.is_empty() => {
                let ([x], [y]) = (src.as_slice(), dst.as_slice()) else {
                    return None;
                };
                Some((s, x, y))
            }
            _ => None,
        }
    }

    // Recover the public spelling for display, even with an unknown label.
    fn singleton(&self) -> Option<(Self, &Self)> {
        if let Row(fs) = self
            && fs.len() == 1
        {
            let (key, ty) = fs.first_key_value()?;
            return Some((Text(key.clone()), ty));
        }
        if let Some((Row(fs), Text(source), target)) = self.selection() {
            return Some((target.clone(), fs.get(source)?));
        }
        None
    }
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
        fn call<P: Phase>(name: &str, args: impl IntoIterator<Item = Term<P>>) -> Term<P> {
            args.into_iter().fold(Const(name.into()), Term::app)
        }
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
                    ("#row.insert", [_, _, k, _, _, Record(patch), base])
                        if let Some(x) = patch.get("value") =>
                    {
                        return write!(f, "insert {k} {x} {base}");
                    }
                    ("#row.union", [s, patch]) if let Some((k, a)) = patch.singleton() => {
                        return call("extend", [k, a.clone(), s.clone()]).fmt(f);
                    }
                    ("#row.write", [s, Row(patch), List(src), List(dst)])
                        if let ([Text(source)], [target]) = (src.as_slice(), dst.as_slice())
                            && let Some(ty) = patch.get(source) =>
                    {
                        return call("extend", [target.clone(), ty.clone(), s.clone()]).fmt(f);
                    }
                    ("#row.overlay", [_, _, l, r, _, _]) => return write!(f, "overlay {l} {r}"),
                    ("#row.merge", [_, _, _, l, r, _, _]) => return write!(f, "merge {l} {r}"),
                    ("#row.override", [_, _, _, l, r, _, _]) => {
                        return write!(f, "override {l} {r}");
                    }
                    ("#map.get", [_, _, map, Text(k), _]) => return write!(f, "{map}.{k}"),
                    ("#map.lookup", [_, _, map, k]) => return write!(f, "{map}[{k}]"),
                    ("#map.probe", [_, _, map, Text(k), _, Lam(..), _]) => {
                        return write!(f, "{map}.{k}");
                    }
                    ("#map.probe", [_, _, map, k, _, _, _]) => return write!(f, "{map}[{k}]"),
                    ("#map.replace", [_, _, _, _, _, map, patch]) => {
                        return write!(f, "override {map} {patch}");
                    }
                    _ => (),
                }
                if let ("=", [_, a, b]) = self.named() {
                    // Keep the public schema predicate in goals and hovers
                    // when conversion leaves an abstract selection stuck.
                    if let Some((s, k, target)) = a.selection()
                        && k == target
                    {
                        if matches!(b, Row(fs) if fs.is_empty()) {
                            return call("Missing", [s.clone(), k.clone()]).fmt(f);
                        }
                        if let Some((key, ty)) = b.singleton()
                            && &key == k
                        {
                            return call("HasField", [s.clone(), key, ty.clone()]).fmt(f);
                        }
                    }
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
                if let ("#product.Row", [List(keys), payload]) = self.named() {
                    if let Some(fields) = keys
                        .iter()
                        .map(|key| {
                            let Text(label) = key else { return None };
                            Some(format!("{label} : {}", payload.product_field(label)?))
                        })
                        .collect::<Option<Vec<_>>>()
                    {
                        return write!(f, "{{ {} }}", fields.join(", "));
                    }
                }
                if let ("Record", [row @ Row(_)]) = self.named() {
                    return write!(f, "{row}");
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
                    if matches!(x, App(..) | Lam(..) | Pi(..)) {
                        write!(f, " ({x})")?
                    } else {
                        write!(f, " {x}")?
                    }
                }
                Ok(())
            }
            Nat(n) => write!(f, "{n}"),
            Text(s) => write!(f, "{s:?}"),
            List(xs) => write!(
                f,
                "[{}]",
                xs.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Row(fs) | Record(fs) => {
                let sep = if matches!(self, Row(_)) { ":" } else { "=" };
                write!(
                    f,
                    "{{ {} }}",
                    fs.iter()
                        .map(|(k, v)| format!("{k} {sep} {v}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
            Proj(r, k) => match r.named() {
                ("#row.copy", [_, Text(source), Text(target), v]) if target == k => {
                    write!(f, "{v}.{source}")
                }
                ("#row.narrow", [_, _, _, v, _]) => write!(f, "{v}.{k}"),
                _ => write!(f, "{r}.{k}"),
            },
            Case(..) => write!(f, "<match>"),
        }
    }
}

#[cfg(test)]
mod canonical_tests {
    use super::*;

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
    fn exported_usage_respects_scopes_and_extension_fields() {
        let lam = |b| Lam(1, "x".into(), Box::new(b));
        let pi = |a, b| Pi(Mode::Explicit, 1, "x".into(), Box::new(a), Box::new(b));
        let x = Local(1, "x".into());
        for body in [
            lam(x.clone()),
            pi(c("Nat"), x.clone()),
            pi(x.clone(), c("Nat")),
            List(vec![x.clone(), lam(c("Nat"))]),
            List(vec![lam(x.clone()), lam(c("Nat"))]),
            Proj(
                Box::new(Record(Fields::from([("k".into(), x.clone())]))),
                "k".into(),
            ),
            c("Nat").annotated(Row(Fields::from([("k".into(), x)]))),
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
            App(Box::new(c("Nat")), vec![]),
            App(Box::new(c("f").app(c("x"))), vec![c("y")]),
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
