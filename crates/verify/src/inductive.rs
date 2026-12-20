use super::*;
use naktam_core::compact;
use std::borrow::Cow;

// Keep constructor positions in application order, including parameters
// and hidden indices. Only eliminator layouts count explicit positions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Slot {
    Hidden,
    Plain,
    Child,
}
impl Slot {
    pub(super) fn children(slots: &[Self]) -> Vec<usize> {
        slots
            .iter()
            .filter(|s| **s != Self::Hidden)
            .enumerate()
            .filter_map(|(i, s)| (*s == Self::Child).then_some(i))
            .collect()
    }
}

// A telescope carries unique local ids. The same representation drives generated
// eliminators, coverage checking, and the runtime's recursive-field layout.
type Telescope = Vec<(Mode, Id, String, Term)>;
pub(super) fn peel(mut ty: Term) -> (Telescope, Term) {
    let mut args = vec![];
    while let Pi(m, i, n, a, b) = ty {
        args.push((m, i, n, *a));
        ty = *b;
    }
    (args, ty)
}
fn bind_all(args: &Telescope, tail: Term) -> Term {
    args.iter().rev().fold(tail, |b, (m, i, n, a)| {
        Pi(m.clone(), *i, n.clone(), Box::new(a.clone()), Box::new(b))
    })
}
fn vars(xs: &Telescope) -> Vec<Term> {
    xs.iter().map(|(_, i, n, _)| Local(*i, n.clone())).collect()
}
pub(super) fn lambdas(vars: impl DoubleEndedIterator<Item = Term>, body: Term) -> Term {
    vars.rev().fold(body, |body, var| {
        let Local(id, name) = var else { unreachable!() };
        Lam(id, name, Box::new(body))
    })
}

impl Elimination {
    pub(super) const ALL: [Self; 5] = [
        Self::Rec,
        Self::Induct,
        Self::Fold,
        Self::Family,
        Self::FamilyTable,
    ];

    pub(super) fn is_family(self) -> bool {
        matches!(self, Self::Family | Self::FamilyTable)
    }

    pub(super) fn name(self, n: &str) -> String {
        let prefix = match self {
            // The prelude's foldNat/foldList have different calling conventions.
            Self::Fold if matches!(n, "Nat" | "List") => "iter",
            Self::Fold => "fold",
            Self::Rec => "rec",
            Self::Induct => "induct",
            Self::FamilyTable => return format!("#familyTable.{n}"),
            Self::Family => return format!("#family.{n}"),
        };
        if let Some((namespace, base)) = n.rsplit_once('.') {
            format!("{namespace}.{prefix}{base}")
        } else {
            format!("{prefix}{n}")
        }
    }
}
impl Checker {
    pub(super) fn inductive(
        &mut self,
        n: &str,
        params: &[String],
        ctors: &naktam_core::Fields,
        span: &Span,
    ) -> Result<()> {
        let err = |msg: String| Diagnostic::new(span.clone(), msg);
        // A file can repeat a prelude declaration (tests/option.nk), but
        // cannot change its constructors or the order of their handlers.
        let previous = self.recursors.get(&Elimination::Fold.name(n));
        let existing = previous.is_some();
        if (self.globals.contains_key(n) && !existing) || special(n) {
            return Err(err(format!("reserved type name `{n}`")));
        }
        let sig = self
            .signatures
            .get(n)
            .cloned()
            .unwrap_or_else(|| params.iter().fold(c("Type"), |t, _| arrow(c("Type"), t)));
        let (mut telescope, sort) = peel(self.nf(&sig));
        if sort != c("Type")
            || telescope.len() < params.len()
            || telescope.iter().any(|(m, ..)| *m != Mode::Explicit)
        {
            return Err(err(format!("{n} must be a family ending in Type")));
        }
        if let Some(fold) = previous
            && (!self.defeq(&sig, &self.globals[n].ty)
                || self.families[n].iter().ne(ctors.iter().map(|(k, _)| k))
                || fold.implicit != params.len() + 1)
        {
            return Err(err(format!("incompatible {n} declaration")));
        }
        self.global(n, sig, Some(span.clone()));
        for (j, (_, i, x, a)) in telescope.iter_mut().enumerate() {
            if *i == 0 {
                *i = self.id()
            }
            if x.is_empty() {
                *x = params
                    .get(j)
                    .cloned()
                    .unwrap_or_else(|| format!("index{j}"));
            }
            if j < params.len() {
                let name = &params[j];
                if params[..j].contains(name) || name == n {
                    return Err(err(format!("invalid parameter `{name}`")));
                }
                self.bind(name, a.clone(), Local(*i, x.clone()), None, false);
            }
        }
        let mut indices = telescope.split_off(params.len());
        for (m, _, _, _) in telescope.iter_mut().chain(indices.iter_mut()) {
            *m = Mode::Implicit;
        }
        let mut constructors = vec![];
        let mut family_elimination = true;
        for (ctor, expr) in ctors {
            if (self.globals.contains_key(ctor) && !existing) || special(ctor) {
                return Err(err(format!("reserved constructor `{ctor}`")));
            }
            let ty = self.form(expr)?;
            if ty.metas() {
                return Err(err(format!("ambiguous constructor {ctor}")));
            }
            let ty = self.lower_type(self.expanded_proofs(&ty, false).unwrap_or(ty));
            let (mut fields, result) = peel(self.nf(&ty));
            for (j, (_, _, x, _)) in fields.iter_mut().enumerate() {
                if x.is_empty() {
                    *x = format!("x{j}")
                }
            }
            let (family, actual) = result.named();
            if family != n
                || actual.len() != params.len() + indices.len()
                || !actual.starts_with(&vars(&telescope))
                || actual.iter().any(|x| x.references_global(n))
            {
                return Err(err(format!(
                    "invalid result type of `{ctor}`; expected {n} with uniform parameters"
                )));
            }
            let mut slots = vec![Slot::Hidden; params.len()];
            for (m, i, _, a) in &fields {
                let forced = *m == Mode::Implicit
                    && actual[params.len()..]
                        .iter()
                        .any(|x| matches!(x, Local(j, _) if i == j));
                if !forced && self.large(a) {
                    family_elimination = false;
                }
                if *m == Mode::Evidence {
                    return Err(err("constructor evidence must be an explicit field".into()));
                }
                if a.references_global(n) {
                    let (head, xs) = a.named();
                    if *m != Mode::Explicit
                        || head != n
                        || !xs.starts_with(&vars(&telescope))
                        || xs.iter().any(|x| x.references_global(n))
                    {
                        return Err(err(format!(
                            "{ctor}: recursive occurrence of {n} must be a strictly positive direct field"
                        )));
                    }
                    slots.push(Slot::Child);
                } else if *m == Mode::Explicit {
                    slots.push(Slot::Plain);
                } else {
                    slots.push(Slot::Hidden);
                }
            }
            let full = bind_all(&telescope, ty);
            if existing && !self.defeq(&full, &self.globals[ctor].ty) {
                return Err(err(format!("incompatible {n} constructor")));
            }
            self.global(ctor, full, expr.binding.clone());
            self.constructors.insert(ctor.clone(), slots);
            constructors.push((ctor.clone(), fields, result));
        }
        self.families
            .insert(n.into(), ctors.iter().map(|x| x.0.clone()).collect());
        self.locals.clear();
        if existing {
            return Ok(());
        }
        for kind in Elimination::ALL {
            if kind.is_family() && !family_elimination {
                continue;
            }
            let name = kind.name(n);
            if self.globals.contains_key(&name) {
                return Err(err(format!("duplicate eliminator {name}")));
            }
            let dependent = kind != Elimination::Fold;
            let param_values = vars(&telescope);
            let domain = call(n, param_values.clone().into_iter().chain(vars(&indices)));
            let mut motive_indices = indices.clone();
            for (m, ..) in &mut motive_indices {
                *m = Mode::Explicit
            }
            let mid = self.id();
            let motive = Local(mid, "result".into());
            let mty = if dependent {
                bind_all(
                    &motive_indices,
                    arrow(
                        domain.clone(),
                        c(if kind == Elimination::Induct {
                            "Prop"
                        } else {
                            "Type"
                        }),
                    ),
                )
            } else {
                c("Type")
            };
            let apply = |ty: &Term, v: Term| {
                if kind == Elimination::FamilyTable {
                    arrow(c("Nat"), c("Type"))
                } else if kind == Elimination::Family {
                    c("Type")
                } else if dependent {
                    ty.named()
                        .1
                        .iter()
                        .skip(params.len())
                        .cloned()
                        .fold(motive.clone(), Term::app)
                        .app(v)
                } else {
                    motive.clone()
                }
            };
            let mut args = telescope.clone();
            if !kind.is_family() {
                args.push((
                    if dependent {
                        Mode::Explicit
                    } else {
                        Mode::Implicit
                    },
                    mid,
                    "result".into(),
                    mty,
                ));
            }
            let mut branches = vec![];
            for (ctor, fields, result) in &constructors {
                let slots = &self.constructors[ctor];
                let built = call(ctor, param_values.clone().into_iter().chain(vars(fields)));
                let mut handler = vec![];
                let mut ih = vec![];
                for ((m, i, x, a), slot) in fields.iter().zip(&slots[params.len()..]) {
                    if *slot == Slot::Child {
                        let h = apply(a, Local(*i, x.clone()));
                        if dependent {
                            handler.push((m.clone(), *i, x.clone(), a.clone()));
                            ih.push((Mode::Explicit, 0, String::new(), h));
                        } else {
                            handler.push((Mode::Explicit, 0, String::new(), h));
                        }
                    } else {
                        handler.push((m.clone(), *i, x.clone(), a.clone()));
                    }
                }
                handler.extend(ih);
                args.push((
                    Mode::Explicit,
                    0,
                    String::new(),
                    bind_all(&handler, apply(result, built)),
                ));
                branches.push((ctor.clone(), Slot::children(slots)));
            }
            args.extend(indices.clone());
            let id = self.id();
            args.push((Mode::Explicit, id, "value".into(), domain.clone()));
            let ty = bind_all(&args, apply(&domain, Local(id, "value".into())));
            if !ty.scoped(0) {
                return Err(err(format!(
                    "{name}: a later field depends on a replaced recursive field"
                )));
            }
            self.global(&name, ty, Some(span.clone()));
            let layout = Recursor {
                branches,
                implicit: telescope.len() + usize::from(!kind.is_family()),
                indices: indices.len(),
                kind,
            };
            if kind == Elimination::Fold {
                let adapter = self.fold_adapter(n, &layout);
                self.defs.insert(name.clone(), adapter);
            }
            self.recursors.insert(name, layout);
        }
        Ok(())
    }
    // None means the scrutinee is stuck, not that this branch failed. Only
    // distinct canonical constructors justify trying a later alternative.
    fn destruct(&self, p: &Pattern, v: &Term, binds: &mut Vec<Term>) -> Option<bool> {
        if !p.constructor {
            if p.name != "_" {
                binds.push(v.clone())
            }
            return Some(true);
        }
        let (k, xs) = self.constructor(v, None)?;
        if k != p.name {
            return Some(false);
        }
        let patterns = if matches!(v, List(_)) {
            p.args.get(1..)?
        } else {
            &p.args
        };
        if patterns.len() != xs.len() {
            return None;
        }
        for (child, x) in patterns.iter().zip(xs.iter()) {
            if !self.destruct(child, x, binds)? {
                return Some(false);
            }
        }
        Some(true)
    }
    pub(super) fn select(&self, arms: &[(Pattern, Term)], v: &Term) -> Option<Term> {
        for (p, b) in arms {
            let mut bindings = vec![];
            if self.destruct(p, v, &mut bindings)? {
                return Some(bindings.into_iter().fold(b.clone(), Term::app));
            }
        }
        None
    }
}
impl<T: Normalize> Eliminate for T {}
pub(super) trait Eliminate: Normalize {
    // A fold is a recursor with a constant motive. Keep *all* field slots
    // while constructing the handler, including hidden indices. Replace
    // recursive fields in place with the hypotheses appended by rec.
    fn fold_adapter(&self, family: &str, layout: &Recursor) -> Term {
        let fresh = || Local(self.id(), String::new());
        let vars = |n: usize| (0..n).map(|_| fresh()).collect::<Vec<_>>();
        let params = vars(layout.implicit - 1);
        let result = fresh();
        let handlers = vars(layout.branches.len());
        let values = vars(layout.indices + 1);
        let motive = lambdas(vars(values.len()).into_iter(), result.clone());
        let mut body = call(&Elimination::Rec.name(family), params.clone()).app(motive);
        for ((ctor, _), handler) in layout.branches.iter().zip(&handlers) {
            let slots = &self.constructors[ctor][params.len()..];
            let fields = vars(slots.len());
            let mut ih = vec![];
            let mut branch = handler.clone();
            for (slot, field) in slots.iter().zip(&fields) {
                branch = if *slot == Slot::Child {
                    let h = fresh();
                    ih.push(h.clone());
                    branch.app(h)
                } else {
                    branch.app(field.clone())
                };
            }
            body = body.app(lambdas(fields.into_iter().chain(ih), branch));
        }
        body = values.iter().cloned().fold(body, Term::app);
        lambdas(
            params
                .into_iter()
                .chain([result])
                .chain(handlers)
                .chain(values),
            body,
        )
    }

    fn is_constructor(&self, v: &Term) -> bool {
        matches!(v, Nat(_) | List(_))
            || self.successor(v).is_some()
            || self.constructors.contains_key(v.named().0)
    }
    // Expose just one constructor. Literal lists carry no type argument;
    // eliminators know it, and patterns skip the uniform parameter.
    fn constructor<'a>(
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
    fn reduce_recursor(
        &self,
        n: &str,
        rec: &Recursor,
        args: &[Term],
        value: &Term,
    ) -> Option<Term> {
        if rec.kind == Elimination::Fold {
            // Only the evaluator uses the fused layout. Conversion unfolds
            // the ordinary checked adapter, including at partial application.
            return None;
        }
        let handlers = rec.implicit + rec.branches.len();
        if args.len() != handlers + rec.indices {
            return None;
        }
        let (k, xs) = self.constructor(value, args.first())?;
        let index = rec.branches.iter().position(|b| b.0 == k)?;
        let slots = self.constructors.get(k)?;
        if xs.len() != slots.len() {
            return None;
        }
        // Beta-reduce literal handlers before forcing the hypotheses. An
        // IH returning a function (e.g. quotient's countdown worker) may
        // occur in several alternative arms; expanding its entire body
        // before choosing an arm would duplicate the recursion tree.
        let apply = |f: Term, x: Term| match f {
            Lam(id, _, body) => self.subst(&body, id, &x),
            f => f.app(x),
        };
        let mut handler = args[rec.implicit + index].clone();
        // Only indexed children need the constructor telescope. Keep later
        // fields bound so substitution cannot rewrite earlier arguments.
        let mut telescope = if rec.indices == 0 {
            None
        } else {
            Some(self.nf(self.global_type(k)?))
        };
        let mut ih = vec![];
        for (i, x) in xs.iter().enumerate() {
            let field = if let Some(ty) = telescope.take() {
                let Pi(_, id, _, domain, rest) = ty else {
                    return None;
                };
                telescope = Some(self.subst(&rest, id, x));
                Some(domain)
            } else {
                None
            };
            if i < rec.parameters() {
                continue;
            }
            if slots[i] == Slot::Child {
                let mut sub = call(n, args[..handlers].iter().cloned());
                if let Some(domain) = field {
                    for index in domain.named().1.iter().skip(rec.parameters()) {
                        sub = sub.app(index.clone());
                    }
                }
                ih.push(sub.app(x.clone()));
            }
            handler = apply(handler, x.clone());
        }
        if matches!(telescope, Some(Pi(..))) {
            return None;
        }
        Some(ih.into_iter().fold(handler, apply))
    }

    fn successor<'a>(&self, v: &'a Term) -> Option<&'a Term> {
        let (x, k) = self.offset(v)?;
        (*k == 1u8.into()).then_some(x)
    }
}

impl Checker {
    fn pattern(
        &mut self,
        p: &Pattern,
        expected: &Term,
        seen: &mut BTreeSet<String>,
    ) -> Result<(Term, Pattern)> {
        let error = |msg: String| Diagnostic::new(p.span.clone(), msg);
        let mut lowered = p.clone();
        if !p.constructor {
            let v = Local(self.id(), p.name.clone());
            if p.name != "_" {
                if !seen.insert(p.name.clone()) {
                    return Err(error(format!("duplicate pattern variable `{}`", p.name)));
                }
                self.bind(
                    &p.name,
                    expected.clone(),
                    v.clone(),
                    Some(p.span.clone()),
                    false,
                );
            } else {
                // An unnamed field can still occur in the types of later fields.
                lowered.name = "#field".into();
                self.bind("", expected.clone(), v.clone(), None, false);
            }
            return Ok((v, lowered));
        }
        let domain = self.nf(expected);
        if !self
            .families
            .get(domain.named().0)
            .is_some_and(|cs| cs.contains(&p.name))
        {
            return Err(error(format!(
                "`{}` is not a constructor of {domain}",
                p.name
            )));
        }
        let Some(view) = self.view(&p.name, &domain).filter(|v| v.compatible) else {
            return Err(error(format!(
                "constructor `{}` does not match {domain}",
                p.name
            )));
        };
        use indices::Argument::*;
        let count = view
            .fields
            .iter()
            .filter(|(arg, _)| matches!(arg, Explicit(_)))
            .count();
        if count != p.args.len() {
            return Err(error(format!("{} expects {count} fields", p.name)));
        }
        self.record(p.span.clone(), &domain, self.globals[&p.name].span.clone());
        lowered.args.clear();
        let mut children = p.args.iter();
        let mut value = c(&p.name);
        let mut substitutions = Vec::new();
        let hidden = |name: &str| Pattern {
            name: name.into(),
            span: p.span.clone(),
            args: vec![],
            constructor: false,
        };
        for (arg, ty) in view.fields {
            let (x, child) = match arg {
                Explicit(id) => {
                    let ty = self.specialize(ty, &substitutions);
                    let (x, child) = self.pattern(children.next().unwrap(), &ty, seen)?;
                    substitutions.push((id, x.clone()));
                    (x, child)
                }
                Bind(x) => {
                    let ty = self.specialize(ty, &substitutions);
                    self.bind("", ty, x.clone(), None, false);
                    (x, hidden("#index"))
                }
                Forced(x) => (self.specialize(x, &substitutions), hidden("_")),
            };
            lowered.args.push(child);
            value = value.app(x);
        }
        for (id, t) in view.refinements {
            let refined = self.specialize(t, &substitutions);
            self.let_values.insert(id, refined);
        }
        Ok((value, lowered))
    }
    pub(super) fn matching(
        &mut self,
        e: &Expr,
        arms: &[(Pattern, Expr)],
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        let Some(Pi(Mode::Explicit, i, _, domain, range)) = expected else {
            return Err(self.error(e, "matching lambda needs an argument or a function type"));
        };
        let mut cases = vec![];
        for (pat, body) in arms {
            let mark = self.locals.len();
            let lets = self.let_values.clone();
            let (value, lowered) = self.pattern(pat, domain, &mut BTreeSet::new())?;
            let mut term = self.check(body, &self.subst(range, *i, &value))?;
            for b in self.locals[mark..].iter().rev() {
                if let Local(id, n) = &b.value {
                    term = Lam(*id, n.clone(), Box::new(term))
                }
            }
            cases.push((lowered, term));
            self.locals.truncate(mark);
            self.let_values = lets;
        }
        if !self.covered(domain, &cases) {
            return Err(self.error(e, format!("non-exhaustive match on {domain}")));
        }
        Ok((Case((), cases), expected.unwrap().clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recursive_child_indices_keep_free_arguments_of_earlier_fields() {
        let mut base = Checker::default();
        base.prelude();
        let data = bundled(
            r"Tree : Nat -> Type
Tree ::= {
  Leaf : (i : Nat) -> Tree i;
  Node : (i : Nat) -> (j : Nat) -> Tree i -> Tree j;
}",
        )
        .unwrap();
        let env = base.checked_library(&data).unwrap();
        let (fields, _) = peel(env.globals["Node"].ty.clone());
        // The outer index happens to have the same ID as Node's second
        // field. Instantiating j must not replace the value supplied for i.
        let outer = Local(fields[1].1, "outer".into());
        let j = Nat(7u8.into());
        let child = call("Leaf", [outer.clone()]);
        let node = call("Node", [outer.clone(), j.clone(), child.clone()]);
        let args = [c("P"), c("leaf"), c("node"), j.clone(), node];
        let ih = call(
            "recTree",
            [c("P"), c("leaf"), c("node"), outer.clone(), child.clone()],
        );
        assert_eq!(
            env.reduce_recursor("recTree", &env.recursors["recTree"], &args[..4], &args[4]),
            Some(call("node", [outer, j, child, ih]))
        );
    }

    #[test]
    fn closed_but_stuck_fields_block_later_patterns() {
        let mut checker = Checker::default();
        checker.prelude();
        let pat = |name: &str, constructor, args| Pattern {
            name: name.into(),
            span: 0..0,
            constructor,
            args,
        };
        let wildcard = pat("_", false, vec![]);
        let first = pat(
            "Some",
            true,
            vec![wildcard.clone(), pat("True", true, vec![])],
        );
        let arms = [(first, c("True")), (wildcard, c("False"))];
        let select = |field| checker.select(&arms, &call("Some", [c("Bool"), field]));
        assert_eq!(select(c("True")), Some(c("True")));
        assert_eq!(select(c("False")), Some(c("False")));
        // This can happen when normalization runs out of fuel. No local or
        // metavariable is present, but the first pattern might still match.
        assert_eq!(
            select(call("#cmp.nat", [Nat(1u8.into()), Nat(1u8.into())])),
            None
        );
    }
}
