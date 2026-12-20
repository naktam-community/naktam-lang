//! Internal terms use fresh binder identities, never textual substitution. Applications
//! include inferred arguments; surface syntax and source ranges are kept separately.
use crate::{Mode, Pattern};
use num_bigint::BigUint;
use std::{collections::BTreeMap, fmt};

pub type Id = u32;
pub type Fields = BTreeMap<String, Term>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Const(String),
    Local(Id, String),
    Meta(Id),
    Pi(Mode, Id, String, Box<Term>, Box<Term>),
    Lam(Id, String, Box<Term>),
    App(Box<Term>, Vec<Term>),
    /// A checked type ascription at a synthesis boundary (value, type).
    Ann(Box<Term>, Box<Term>),
    /// A single proof derivation to be checked against the expected type.
    Certificate(Id),
    Case(Vec<(Pattern, Term)>),
    Nat(BigUint),
    Text(String),
    List(Vec<Term>),
    Row(Fields),
    Record(Fields),
    Proj(Box<Term>, String),
}
use Term::*;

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
    pub fn app(self, x: Term) -> Term {
        match self {
            App(f, mut xs) => {
                xs.push(x);
                App(f, xs)
            }
            f => App(Box::new(f), vec![x]),
        }
    }
    pub fn split(&self) -> (&Term, &[Term]) {
        match self {
            App(f, xs) => (f, xs),
            _ => (self, &[]),
        }
    }
    pub fn named(&self) -> (&str, &[Term]) {
        let (head, xs) = self.split();
        if let Const(n) = head {
            (n, xs)
        } else {
            ("", xs)
        }
    }
    pub fn map_children(&self, mut f: impl FnMut(&Self) -> Self) -> Self {
        match self {
            Pi(m, i, n, a, b) => Pi(m.clone(), *i, n.clone(), Box::new(f(a)), Box::new(f(b))),
            Lam(i, n, b) => Lam(*i, n.clone(), Box::new(f(b))),
            Ann(x, ty) => Ann(Box::new(f(x)), Box::new(f(ty))),
            App(g, xs) => {
                let head = f(g);
                xs.iter().map(f).fold(head, Term::app)
            }
            Case(arms) => Case(arms.iter().map(|(p, b)| (p.clone(), f(b))).collect()),
            List(xs) => List(xs.iter().map(f).collect()),
            Record(fs) => Record(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect()),
            Row(fs) => Row(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect()),
            Proj(r, k) => Proj(Box::new(f(r)), k.clone()),
            x => x.clone(),
        }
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
    pub fn children(&self, mut f: impl FnMut(&Term)) {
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
            Case(arms) => arms.iter().for_each(|(_, b)| f(b)),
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
    /// All free locals must have been introduced before `limit`. At a module
    /// boundary no free locals are allowed, so the limit is zero.
    pub fn scoped(&self, limit: Id) -> bool {
        self.scope(limit, &mut vec![], false)
    }
    /// Replay needs the original tree to be closed and canonical. Opening
    /// a binder could otherwise hide a shadowed pattern ID from structural
    /// descent, or flatten a malformed application before checking it.
    pub fn closed(&self) -> bool {
        self.scope(0, &mut vec![], true)
    }
    fn scope(&self, limit: Id, bound: &mut Vec<Id>, replay: bool) -> bool {
        match self {
            Local(i, _) => *i != 0 && (*i < limit || bound.contains(i)),
            Meta(_) | Lam(0, ..) if replay => false,
            App(f, xs) if replay && (xs.is_empty() || matches!(**f, App(..))) => false,
            Lam(i, _, b) | Pi(_, i, _, _, b) => {
                if replay && *i != 0 && bound.contains(i) {
                    return false;
                }
                if let Pi(_, _, _, a, _) = self
                    && !a.scope(limit, bound, replay)
                {
                    return false;
                }
                bound.push(*i);
                let ok = b.scope(limit, bound, replay);
                bound.pop();
                ok
            }
            _ => {
                let mut ok = true;
                self.children(|x| ok = ok && x.scope(limit, bound, replay));
                ok
            }
        }
    }
    pub fn metas(&self) -> bool {
        self.any(&|x| matches!(x, Meta(_)))
    }
    // Recover the public spelling for display, even with an unknown label.
    fn singleton(&self) -> Option<(Term, &Term)> {
        if let Row(fs) = self
            && fs.len() == 1
        {
            let (key, ty) = fs.first_key_value()?;
            return Some((Text(key.clone()), ty));
        }
        if let ("#row.select", [Row(fs), Text(source), target]) = self.named() {
            return Some((target.clone(), fs.get(source)?));
        }
        None
    }
    fn comparison(&self) -> Option<(&Term, &Term)> {
        match self.named() {
            ("#cmp.nat" | "#cmp.bool", [x, y])
            | ("#cmp.text", [_, x, y])
            | ("#cmp.option" | "#cmp.list", [_, _, x, y]) => Some((x, y)),
            _ => None,
        }
    }
}
impl fmt::Display for Term {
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
                    Mode::Implicit => write!(f, "{{{n} : {a}}}")?,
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
                    ("#row.overlay", [_, _, l, r]) => return write!(f, "overlay {l} {r}"),
                    ("#row.merge", [_, _, _, l, r]) => return write!(f, "merge {l} {r}"),
                    ("#row.override", [_, _, _, l, r]) => return write!(f, "override {l} {r}"),
                    ("#map.get", [_, _, _, probe])
                        if let ("#map.probe", [_, _, map, Text(k)]) = probe.named() =>
                    {
                        return write!(f, "{map}.{k}");
                    }
                    ("#map.lookup", [_, _, probe])
                        if let ("#map.probe", [_, _, map, k]) = probe.named() =>
                    {
                        return write!(f, "{map}[{k}]");
                    }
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
                    if let ("#row.select", [s, k, target]) = a.named()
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
            Case(_) => write!(f, "<match>"),
        }
    }
}
