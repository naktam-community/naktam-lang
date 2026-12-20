use super::*;
use naktam_core::compact;
use std::borrow::Cow;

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
impl Elimination {
    pub(super) const ALL: [Self; 3] = [Self::Fold, Self::Rec, Self::Induct];

    pub(super) fn name(self, n: &str) -> String {
        let prefix = match self {
            // The prelude's foldNat/foldList have different calling conventions.
            Self::Fold if matches!(n, "Nat" | "List") => "iter",
            Self::Fold => "fold",
            Self::Rec => "rec",
            Self::Induct => "induct",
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
        for (ctor, expr) in ctors {
            if (self.globals.contains_key(ctor) && !existing) || special(ctor) {
                return Err(err(format!("reserved constructor `{ctor}`")));
            }
            let ty = self.form(expr)?;
            if ty.metas() {
                return Err(err(format!("ambiguous constructor {ctor}")));
            }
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
            let mut recursive = vec![];
            let mut arity = 0;
            for (m, _, _, a) in &fields {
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
                    recursive.push(arity);
                }
                if *m == Mode::Explicit {
                    arity += 1
                }
            }
            let full = bind_all(&telescope, ty);
            if existing && !self.defeq(&full, &self.globals[ctor].ty) {
                return Err(err(format!("incompatible {n} constructor")));
            }
            self.global(ctor, full, expr.binding.clone());
            self.arities.insert(ctor.clone(), arity);
            constructors.push((ctor.clone(), fields, result, recursive));
        }
        self.families
            .insert(n.into(), ctors.iter().map(|x| x.0.clone()).collect());
        self.locals.clear();
        if existing {
            return Ok(());
        }
        for kind in Elimination::ALL {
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
                if dependent {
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
            let mut branches = vec![];
            for (ctor, fields, result, recursive) in &constructors {
                let built = call(ctor, param_values.clone().into_iter().chain(vars(fields)));
                let mut handler = vec![];
                let mut ih = vec![];
                let mut j = 0;
                for (m, i, x, a) in fields {
                    if *m == Mode::Explicit && recursive.contains(&j) {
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
                    j += usize::from(*m == Mode::Explicit);
                }
                handler.extend(ih);
                args.push((
                    Mode::Explicit,
                    0,
                    String::new(),
                    bind_all(&handler, apply(result, built)),
                ));
                branches.push((ctor.clone(), recursive.clone()));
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
            self.recursors.insert(
                name,
                Recursor {
                    branches,
                    implicit: telescope.len() + 1,
                    indices: indices.len(),
                    kind,
                },
            );
        }
        Ok(())
    }
    pub(super) fn is_constructor(&self, v: &Term) -> bool {
        matches!(v, Nat(_) | List(_))
            || successor(v).is_some()
            || self.arities.contains_key(v.named().0)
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
            _ if let Some(x) = successor(v) => {
                Some((compact::SUCC, Cow::Borrowed(std::slice::from_ref(x))))
            }
            _ => {
                let (name, args) = v.named();
                self.arities
                    .contains_key(name)
                    .then_some((name, Cow::Borrowed(args)))
            }
        }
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
    pub(super) fn reduce_recursor(&self, n: &str, args: &[Term]) -> Option<Term> {
        let rec = self.recursors.get(n)?;
        let value = args.last()?;
        let handlers = rec.implicit + rec.branches.len();
        if args.len() != handlers + rec.indices + 1 {
            return None;
        }
        let (k, xs) = self.constructor(value, args.first())?;
        let (index, (_, recursive)) = rec.branches.iter().enumerate().find(|(_, b)| b.0 == k)?;
        let mut handler = args[rec.implicit + index].clone();
        let (fields, _) = peel(self.nf(&self.globals.get(k)?.ty));
        if fields.len() != xs.len() {
            return None;
        }
        let mut explicit = 0;
        let mut ih = vec![];
        for (i, ((mode, _, _, _), x)) in fields
            .iter()
            .zip(xs.iter())
            .enumerate()
            .skip(rec.implicit - 1)
        {
            if *mode == Mode::Explicit && recursive.contains(&explicit) {
                let mut ty = fields[i].3.clone();
                for (j, (_, id, ..)) in fields[..i].iter().enumerate() {
                    ty = ty.subst(*id, &xs[j]);
                }
                let sub = call(
                    n,
                    args[..handlers]
                        .iter()
                        .cloned()
                        .chain(ty.named().1.iter().skip(rec.implicit - 1).cloned()),
                )
                .app(x.clone());
                if rec.kind != Elimination::Fold {
                    handler = handler.app(x.clone());
                    ih.push(sub)
                } else {
                    handler = handler.app(sub)
                }
            } else {
                handler = handler.app(x.clone())
            }
            explicit += usize::from(*mode == Mode::Explicit);
        }
        Some(ih.into_iter().fold(handler, Term::app))
    }
}

fn successor(v: &Term) -> Option<&Term> {
    match v.named() {
        ("+", [x, Nat(n)]) if *n == 1u8.into() => Some(x),
        _ => None,
    }
}

struct View {
    fields: Vec<(Id, Term)>,
    value: Term,
    compatible: bool,
    hidden: BTreeMap<usize, (Id, Term)>,
    refinements: Vec<(Id, Term)>,
}
impl Checker {
    // Only a provable constructor/index clash removes a coverage obligation. A
    // failed unification on a neutral index is not evidence of impossibility.
    fn disjoint(&self, a: &Term, b: &Term) -> bool {
        match (a, b) {
            (Nat(x), Nat(y)) => x != y,
            (Nat(x), y) | (y, Nat(x)) => matches!(y.named(),("+",[_,Nat(k)]) if x<k),
            (Text(x), Text(y)) => x != y,
            _ => {
                let (f, xs) = a.named();
                let (g, ys) = b.named();
                if self.arities.contains_key(f) && self.arities.contains_key(g) && f != g {
                    return true;
                }
                f == g
                    && self.families.contains_key(f)
                    && xs.iter().zip(ys).any(|(x, y)| self.disjoint(x, y))
            }
        }
    }
    // Inference may *choose* an argument that makes two expressions equal.
    // In a pattern we must instead prove that every matching constructor has
    // that argument. Only invert injective heads, never arbitrary applications
    // (e.g. n - 1 = k - 1 does not imply n = k for truncated subtraction).
    fn invert(&mut self, a: &Term, b: &Term, first: Id) -> bool {
        let (a, b) = (self.nf(a), self.nf(b));
        if self.defeq(&a, &b) {
            return true;
        }
        match (&a, &b) {
            (Meta(i), Meta(j)) if i < j && *j >= first => self.solve(*j, &a),
            (Meta(i), x) | (x, Meta(i)) if *i >= first => self.solve(*i, x),
            (Nat(n), t) | (t, Nat(n)) => match t.named() {
                ("+", [x, Nat(k)]) if n >= k => self.invert(x, &Nat(n - k), first),
                _ => false,
            },
            _ => match (a.named(), b.named()) {
                (("+", [x, Nat(k)]), ("+", [y, Nat(l)])) if k == l => self.invert(x, y, first),
                ((f, xs), (g, ys))
                    if f == g
                        && xs.len() == ys.len()
                        && (self.families.contains_key(f)
                            || self.arities.contains_key(f)
                            || matches!(f, "Record" | "KnownMap")) =>
                {
                    xs.iter().zip(ys).all(|(x, y)| self.invert(x, y, first))
                }
                _ => false,
            },
        }
    }
    fn view(&mut self, ctor: &str, domain: &Term) -> Option<View> {
        let mut ty = self.nf(&self.globals.get(ctor)?.ty);
        let first = self.id();
        let mut fields = vec![];
        let mut hidden = BTreeMap::new();
        let mut v = c(ctor);
        while let Pi(mode, id, n, a, b) = ty {
            let i = self.id();
            let x = if mode == Mode::Explicit {
                fields.push((i, *a));
                Local(i, n)
            } else {
                hidden.insert(v.named().1.len(), (i, *a));
                Meta(i)
            };
            ty = b.subst(id, &x);
            v = v.app(x);
        }
        // Instantiate constructor parameters independently in each branch. An
        // index such as n in Vec a n may refine to 0 or k+1, but a fixed index
        // cannot be changed, and no refinement escapes to another branch.
        let old = self.solutions.clone();
        let scopes = self.scopes.clone();
        let small = self.small.clone();
        let mut target = domain.clone();
        let mut refined = vec![];
        for (lhs, rhs) in ty.named().1.iter().zip(domain.named().1) {
            if let Local(i, _) = rhs
                && !matches!(lhs, Meta(_))
                && !lhs.any(&|v| v == rhs)
            {
                let x = self.meta();
                target = target.subst(*i, &x);
                refined.push((*i, x));
            }
        }
        // Coverage must not drop a constructor based on a partial assignment.
        let clash = self.disjoint(&self.nf(&ty), domain);
        let compatible = self.invert(&ty, &target, first);
        for (i, _) in hidden.values() {
            self.solutions
                .entry(*i)
                .or_insert_with(|| Local(*i, format!("_{i}")));
        }
        let value = self.zonk(&v);
        let fields = fields.into_iter().map(|(i, a)| (i, self.nf(&a))).collect();
        let hidden = hidden
            .into_iter()
            .map(|(pos, (i, a))| (pos, (i, self.nf(&a))))
            .collect();
        let refinements = refined
            .into_iter()
            .map(|(i, v)| (i, self.zonk(&v)))
            .filter(|(i, v)| !v.metas() && !v.any(&|t| matches!(t,Local(j,_) if i==j)))
            .collect();
        self.solutions = old;
        self.scopes = scopes;
        self.small = small;
        if clash {
            None
        } else {
            Some(View {
                fields,
                value,
                compatible,
                hidden,
                refinements,
            })
        }
    }
    pub(super) fn pattern(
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
        let Some(mut view) = self.view(&p.name, &domain).filter(|v| v.compatible) else {
            return Err(error(format!(
                "constructor `{}` does not match {domain}",
                p.name
            )));
        };
        if view.fields.len() != p.args.len() {
            return Err(error(format!(
                "{} expects {} fields",
                p.name,
                view.fields.len()
            )));
        }
        self.record(p.span.clone(), &domain, self.globals[&p.name].span.clone());
        lowered.args.clear();
        let mut index = 0;
        for pos in 0..view.value.named().1.len() {
            if let Some((id, ty)) = view.hidden.get(&pos) {
                let arg = &view.value.named().1[pos];
                let bind = matches!(arg,Local(i,_) if i==id);
                if bind {
                    self.bind("", ty.clone(), arg.clone(), None, false)
                }
                lowered.args.push(Pattern {
                    name: if bind { "#index" } else { "_" }.into(),
                    span: p.span.clone(),
                    args: vec![],
                    constructor: false,
                });
                continue;
            }
            let (i, ty) = view.fields[index].clone();
            let (value, child) = self.pattern(&p.args[index], &ty, seen)?;
            lowered.args.push(child);
            view.value = view.value.subst(i, &value);
            for (_, ty) in &mut view.fields[index + 1..] {
                *ty = ty.subst(i, &value)
            }
            for (_, ty) in &mut view.refinements {
                *ty = ty.subst(i, &value)
            }
            index += 1;
        }
        self.let_values.extend(view.refinements);
        Ok((view.value, lowered))
    }
    pub(super) fn covered(
        &mut self,
        types: &[Term],
        rows: Vec<Vec<Option<&Pattern>>>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if rows.is_empty() {
            return false;
        }
        if rows
            .iter()
            .any(|r| r.iter().all(|p| p.is_none_or(|p| !p.constructor)))
        {
            return true;
        }
        let Some(col) =
            (0..types.len()).find(|&j| rows.iter().any(|r| r[j].is_some_and(|p| p.constructor)))
        else {
            return false;
        };
        let Some(cs) = self.families.get(types[col].named().0).cloned() else {
            return false;
        };
        for k in cs {
            let Some(view) = self.view(&k, &types[col]) else {
                continue;
            };
            let mut subtypes = types.to_vec();
            subtypes.remove(col);
            subtypes.extend(view.fields.iter().map(|(_, a)| a.clone()));
            let mut specialized = vec![];
            for row in &rows {
                let mut r = row.clone();
                if let Some(p) = r.remove(col).filter(|p| p.constructor) {
                    if p.name != k {
                        continue;
                    }
                    r.extend(p.args.iter().map(Some));
                } else {
                    r.extend(vec![None; view.fields.len()]);
                }
                specialized.push(r);
            }
            if !self.covered(&subtypes, specialized, budget) {
                return false;
            }
        }
        true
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
            let mut term = self.check(body, &range.subst(*i, &value))?;
            for b in self.locals[mark..].iter().rev() {
                if let Local(id, n) = &b.value {
                    term = Lam(*id, n.clone(), Box::new(term))
                }
            }
            cases.push((lowered, term));
            self.locals.truncate(mark);
            self.let_values = lets;
        }
        if !self.covered(
            &[self.nf(domain)],
            arms.iter().map(|(p, _)| vec![Some(p)]).collect(),
            &mut 10000,
        ) {
            return Err(self.error(e, format!("non-exhaustive match on {domain}")));
        }
        Ok((Case(cases), expected.unwrap().clone()))
    }
    // Check the actual elaborated calls. In particular, implicit arguments and
    // lambdas have no surface syntax and can shadow names in a source pattern.
    pub(super) fn structural(
        &self,
        name: &str,
        source: Option<&Expr>,
        value: &Term,
        ty: &Term,
    ) -> Result<usize> {
        let mut body = value;
        let mut index = 0;
        while let Lam(_, _, next) = body {
            index += 1;
            body = next;
        }
        let Case(arms) = body else {
            return Err(Diagnostic::new(
                source.and_then(|e| e.span.clone()),
                "recursion requires a matching lambda on the decreasing parameter",
            ));
        };
        let (params, _) = peel(self.nf(ty));
        let Some((Mode::Explicit, _, _, domain)) = params.get(index) else {
            return Err(Diagnostic::new(
                source.and_then(|e| e.span.clone()),
                "missing decreasing parameter",
            ));
        };
        let rec = self
            .recursors
            .get(&Elimination::Fold.name(domain.named().0));
        let mut source = source;
        while let Some(E::Lambda(_, _, next)) = source.map(|e| &e.kind) {
            source = Some(next);
        }
        for (j, (pat, rhs)) in arms.iter().enumerate() {
            let mut smaller = BTreeSet::new();
            let mut body = rhs;
            self.pattern_locals(pat, rec, false, &mut body, &mut smaller)?;
            if !decreases(body, name, index, &smaller) {
                let at = match source.map(|e| &e.kind) {
                    Some(E::Match(arms)) => arms.get(j).and_then(|(_, e)| e.span.clone()),
                    _ => source.and_then(|e| e.span.clone()),
                };
                return Err(Diagnostic::new(
                    at,
                    "recursive call does not decrease structurally",
                ));
            }
        }
        Ok(index)
    }

    // Selection feeds a branch one lambda argument per binding, in pattern
    // order (including hidden indices). Follow only recursive constructor edges.
    fn pattern_locals<'a>(
        &self,
        pat: &Pattern,
        rec: Option<&Recursor>,
        smaller: bool,
        body: &mut &'a Term,
        ids: &mut BTreeSet<Id>,
    ) -> Result<()> {
        if !pat.constructor {
            if pat.name != "_" {
                let Lam(id, _, next) = *body else {
                    return Err(Diagnostic::new(pat.span.clone(), "missing pattern binder"));
                };
                if smaller {
                    ids.insert(*id);
                }
                *body = next;
            }
            return Ok(());
        }
        let recursive = rec.and_then(|r| r.branches.iter().find(|b| b.0 == pat.name));
        let (fields, _) = peel(self.nf(&self.globals[&pat.name].ty));
        let mut explicit = 0;
        for (child, (mode, ..)) in pat.args.iter().zip(fields) {
            let edge =
                mode == Mode::Explicit && recursive.is_some_and(|(_, js)| js.contains(&explicit));
            self.pattern_locals(child, if edge { rec } else { None }, edge, body, ids)?;
            explicit += usize::from(mode == Mode::Explicit);
        }
        Ok(())
    }
}

fn decreases(t: &Term, name: &str, index: usize, smaller: &BTreeSet<Id>) -> bool {
    let (head, args) = t.split();
    if matches!(head, Const(n) if n == name) {
        return matches!(args.get(index), Some(Local(i, _)) if smaller.contains(i))
            && args.iter().all(|x| decreases(x, name, index, smaller));
    }
    let mut ok = true;
    t.children(|x| ok = ok && decreases(x, name, index, smaller));
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(select(call("==", [Nat(1u8.into()), Nat(1u8.into())])), None);
    }
}
