use super::*;
pub(super) use naktam_kernel::{Slot, lambdas};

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
impl Checker {
    // A family type can stay unchanged while its branches are renamed. Keep
    // reads of branch names and slots distinct from reads of global types.
    pub(super) fn family_branches(&self, name: &str) -> Option<&[String]> {
        #[cfg(test)]
        return naktam_kernel::testing::lookup_family(self, name);
        #[cfg(not(test))]
        self.families.get(name).map(Vec::as_slice)
    }

    pub(super) fn constructor_slots(&self, name: &str) -> Option<&[Slot]> {
        #[cfg(test)]
        return naktam_kernel::testing::lookup_constructor(self, name);
        #[cfg(not(test))]
        self.constructors.get(name).map(Vec::as_slice)
    }

    pub(super) fn recursor_layout(&self, name: &str) -> Option<&Recursor> {
        #[cfg(test)]
        return naktam_kernel::testing::lookup_recursor(self, name);
        #[cfg(not(test))]
        self.recursors.get(name)
    }

    pub(super) fn inductive(
        &mut self,
        n: &str,
        params: &[String],
        ctors: &naktam_core::Fields,
        span: &Span,
    ) -> Result<()> {
        let err = |msg: String| Diagnostic::new(span.clone(), msg);
        // A file can repeat a prelude declaration (tests/maybe.nk), but
        // cannot change its constructors or the order of their handlers.
        let previous = self.recursor_layout(&Elimination::Fold.name(n));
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
                || self
                    .family_branches(n)
                    .unwrap()
                    .iter()
                    .ne(ctors.iter().map(|(k, _)| k))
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
            self.finish_dictionaries()?;
            let ty = self.zonk(&ty);
            if ty.metas() {
                return Err(err(format!("ambiguous constructor {ctor}")));
            }
            let ty = self.lower_type(self.expanded_proofs(&ty, false).unwrap_or(ty));
            self.require_lowered(ctor, expr, &ty)?;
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
                if self.dictionaries.binders.contains_key(i) {
                    return Err(err(
                        "constructor dictionaries must be explicit fields".into()
                    ));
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
        self.truncate_locals(0);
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
                let slots = self.constructor_slots(ctor).unwrap();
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
                self.define(name.clone(), adapter);
            }
            self.recursors.insert(name, layout);
        }
        // Only source declarations participate. Repeating a prelude type
        // (handled above) must not make Nat, List etc. searchable.
        if !self.builtin {
            self.dictionaries.inductives.insert(n.into(), params.len());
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
impl Checker {
    fn pattern(
        &mut self,
        p: &Pattern,
        expected: &Term,
        seen: &mut BTreeSet<String>,
    ) -> Result<(Term, Pattern)> {
        if p.is_record() {
            let expanded = self.product_pattern(p, &self.nf(expected))?;
            return self.pattern(&expanded, expected, seen);
        }
        let error = |msg: String| Diagnostic::new(p.span.clone(), msg);
        // Do not clone the entire expanded product at every constructor.
        let mut lowered = Pattern::variable(p.name.clone(), p.span.clone());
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
            .family_branches(domain.named().0)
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
        if !p.span.is_empty() {
            self.record(p.span.clone(), &domain, self.globals[&p.name].span.clone());
        }
        lowered.constructor = true;
        let mut children = p.args.iter();
        let mut value = c(&p.name);
        let mut substitutions = Vec::new();
        let hidden = |name: &str| Pattern::variable(name.into(), p.span.clone());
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
            self.truncate_locals(mark);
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
            fields: vec![],
            rest: None,
            constructor,
            args,
        };
        let wildcard = pat("_", false, vec![]);
        let first = pat(
            "Just",
            true,
            vec![wildcard.clone(), pat("True", true, vec![])],
        );
        let arms = [(first, c("True")), (wildcard, c("False"))];
        let select = |field| checker.select(&arms, &call("Just", [c("Bool"), field]));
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
