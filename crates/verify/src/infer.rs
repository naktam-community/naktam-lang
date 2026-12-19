use super::*;

impl Checker {
    pub(super) fn form(&mut self, e: &Expr) -> Result<Term> {
        let (value, ty) = self.judge(e, None)?;
        if !matches!(self.nf(&ty).named(), ("Type" | "Prop" | "#Kind", [])) {
            return Err(self.error(e, format!("expected a type, found {ty}")));
        }
        Ok(self.zonk(&value))
    }
    pub(super) fn check(&mut self, e: &Expr, ty: &Term) -> Result<Term> {
        self.judge(e, Some(ty)).map(|j| j.0)
    }
    fn mismatch(&self, e: &Expr, expected: &Term, actual: &Term) -> Diagnostic {
        let (want, got) = (self.nf(expected), self.nf(actual));
        if let (("=", [a, ..]), ("=", [b, ..])) = (want.named(), got.named())
            && !self.defeq(a, b)
        {
            return self.error(
                e,
                format!("Type mismatch: expected equality over ({a}), found equality over ({b})"),
            );
        }
        self.error(e, format!("Type mismatch: expected {want}, found {got}"))
    }
    pub(super) fn judge(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        let mark = self.locals.len();
        let expected = expected.map(|t| self.nf(t));
        let result = self.infer(e, expected.as_ref());
        self.locals.truncate(mark);
        let (v, ty) = result?;
        if let Some(want) = &expected
            && !self.unify(&ty, want)
        {
            return Err(self.mismatch(e, want, &ty));
        }
        let ty = self.zonk(&ty);
        if !self.builtin
            && !matches!(e.kind, E::Hole)
            && let Some(span) = &e.span
        {
            let def = if let E::Var(n) = &e.kind {
                self.find(n).and_then(|b| b.span.clone())
            } else {
                None
            };
            self.record(span.clone(), &ty, def);
        }
        Ok((v, ty))
    }
    fn infer(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        if let Some(Pi(mode @ (Mode::Implicit | Mode::Evidence), i, n, a, b)) = expected {
            let id = self.id();
            let value = Local(id, n.clone());
            self.bind(n, *a.clone(), value.clone(), None, *mode == Mode::Evidence);
            let body = self.check(e, &b.subst(*i, &value))?;
            return Ok((
                Lam(id, n.clone(), Box::new(body)),
                expected.unwrap().clone(),
            ));
        }
        Ok(match &e.kind {
            E::Hole => return self.hole(e, expected),
            E::Num(n) => (
                Nat(n
                    .parse()
                    .map_err(|_| self.error(e, "invalid natural number"))?),
                c("Nat"),
            ),
            E::Text(s) => (Text(s.clone()), c("Text")),
            E::Concat(xs) => (
                call(
                    "#concat",
                    xs.iter()
                        .map(|x| self.check(x, &c("Text")))
                        .collect::<Result<Vec<_>>>()?,
                ),
                c("Text"),
            ),
            E::Var(n) if (n == "evidence" || n == "Refl") && self.find(n).is_none() => {
                let goal = expected
                    .ok_or_else(|| self.error(e, format!("{n} needs an expected proposition")))?;
                self.require(goal, n == "Refl", e)?;
                (c("#proof"), goal.clone())
            }
            E::Var(_) | E::App(..) => return self.application(e, expected),
            E::Pi(mode, name, a, b) => {
                let (ty, sort) = self.judge(a, None)?;
                let sort = self.nf(&sort);
                if !matches!(sort.named(), ("Type" | "Prop" | "#Kind", []))
                    || (*mode == Mode::Evidence && sort != c("Prop"))
                {
                    return Err(self.error(a, "expected a type, or a proposition for evidence"));
                }
                let id = self.id();
                self.bind(
                    name,
                    ty.clone(),
                    Local(id, name.clone()),
                    binder(e, name),
                    *mode == Mode::Evidence,
                );
                let (rest, k) = self.judge(b, None)?;
                let k = self.nf(&k);
                if !matches!(k.named(), ("Type" | "Prop" | "#Kind", [])) {
                    return Err(self.error(b, "expected a result type"));
                }
                let universe = if k != c("Prop") && sort == c("#Kind") {
                    c("#Kind")
                } else {
                    k
                };
                (
                    Pi(mode.clone(), id, name.clone(), Box::new(ty), Box::new(rest)),
                    universe,
                )
            }
            E::Lambda(name, ann, body) => {
                let domain = if let Some(ann) = ann {
                    self.form(ann)?
                } else if let Some(Pi(_, _, _, a, _)) = expected {
                    *a.clone()
                } else {
                    self.meta()
                };
                let id = self.id();
                let var = Local(id, name.clone());
                let target = if let Some(Pi(_, j, _, a, b)) = expected {
                    if !self.unify(&domain, a) {
                        return Err(self.error(
                            e,
                            format!("Type mismatch: expected parameter {a}, found {domain}"),
                        ));
                    }
                    Some(b.subst(*j, &var))
                } else {
                    None
                };
                self.bind(name, domain.clone(), var, binder(e, name), false);
                let (value, ty) = self.judge(body, target.as_ref())?;
                (
                    Lam(id, name.clone(), Box::new(value)),
                    Pi(
                        Mode::Explicit,
                        id,
                        name.clone(),
                        Box::new(domain),
                        Box::new(ty),
                    ),
                )
            }
            E::Match(arms) => return self.matching(e, arms, expected),
            E::Block(fields, last) => {
                let mut lets = vec![];
                for (name, x) in fields {
                    let (v, ty) = self.judge(x, None)?;
                    if self.zonk(&ty).metas() || self.zonk(&v).metas() {
                        return Err(self.error(x, format!("ambiguous type for `{name}`")));
                    }
                    let id = self.id();
                    self.let_values.insert(id, v.clone());
                    self.bind(name, ty, Local(id, name.clone()), x.binding.clone(), false);
                    lets.push((id, name, v));
                }
                let (mut body, mut ty) = self.judge(last, expected)?;
                for (id, name, v) in lets.into_iter().rev() {
                    // Retain sharing in the executable term; substitute only in its dependent type.
                    ty = ty.subst(id, &v);
                    body = Lam(id, name.clone(), Box::new(body)).app(v);
                }
                (body, ty)
            }
            E::List(xs) => {
                let ty = match expected.map(Term::named) {
                    Some(("List", [a])) => a.clone(),
                    _ => self.implicit(&c("Type")),
                };
                let vs = xs
                    .iter()
                    .map(|x| self.check(x, &ty))
                    .collect::<Result<_>>()?;
                (List(vs), call("List", [ty]))
            }
            E::Record(is_type, fields) => return self.record_expr(*is_type, fields, expected),
            E::Field(r, k) => return self.project(e, r, k),
            E::Lookup(r, k) => {
                let (value, ty) = self.judge(r, None)?;
                let item = match self.nf(&ty).named() {
                    ("Packages", [_]) => c("Drv"),
                    ("KnownMap", [a, _]) => a.clone(),
                    _ => return Err(self.error(r, "lookup expects a package set or known map")),
                };
                (
                    call("#lookup", [value, self.check(k, &c("Text"))?]),
                    call("Option", [item]),
                )
            }
            E::Binary(op, a, b) => {
                if matches!(op.as_str(), "===" | "==" | "!=") {
                    let (x, ty) = self.judge(a, None)?;
                    let y = self.check(b, &ty)?;
                    if op != "===" && !self.comparable(&self.nf(&ty)) {
                        return Err(
                            self.error(e, "computational equality is not defined at this type")
                        );
                    }
                    if op == "===" {
                        // The endpoints alone do not identify their type: all
                        // synthesized proofs, for example, erase to #proof.
                        (call("=", [ty, x, y]), c("Prop"))
                    } else {
                        (call(op, [x, y]), c("Bool"))
                    }
                } else {
                    let (x, y) = (self.check(a, &c("Nat"))?, self.check(b, &c("Nat"))?);
                    if op == "/" {
                        self.discharge(&[call(">", [y.clone(), Nat(0u8.into())])], b)?;
                    }
                    let ty = if matches!(op.as_str(), "+" | "-" | "*" | "/") {
                        "Nat"
                    } else {
                        "Prop"
                    };
                    (call(op, [x, y]), c(ty))
                }
            }
        })
    }
    fn comparable(&self, ty: &Term) -> bool {
        match ty.named() {
            ("Nat" | "Text" | "Bool", []) => true,
            ("List" | "Option", [x]) => self.comparable(x),
            _ => false,
        }
    }
    pub(super) fn instantiate(
        &mut self,
        mut v: Term,
        ty: Term,
        obligations: &mut Vec<Term>,
    ) -> Judgment {
        let mut ty = self.nf(&ty);
        while let Pi(mode @ (Mode::Implicit | Mode::Evidence), i, _, a, b) = ty {
            let arg = if mode == Mode::Implicit {
                self.implicit(&a)
            } else {
                obligations.push(*a);
                c("#proof")
            };
            ty = self.nf(&b.subst(i, &arg));
            v = v.app(arg);
        }
        (v, ty)
    }
    fn application(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        let (f, args) = spine(e);
        let mut obligations = vec![];
        let mut skip = 0;
        let mut result = match &f.kind {
            E::Var(n) => {
                if special(n) && self.find(n).is_none() {
                    return self.special(e, n, &args, expected);
                }
                let binding = self
                    .find(n)
                    .cloned()
                    .ok_or_else(|| self.error(f, format!("Unknown identifier `{n}`")))?;
                if !args.is_empty()
                    && !self.builtin
                    && let Some(span) = &f.span
                {
                    self.record(span.clone(), &binding.ty, binding.span);
                }
                self.instantiate(binding.value, binding.ty, &mut obligations)
            }
            E::Match(_) | E::Lambda(_, None, _) if !args.is_empty() => {
                let (v, domain) = self.judge(args[0], None)?;
                let range = if args.len() == 1 {
                    expected.cloned().unwrap_or_else(|| self.meta())
                } else {
                    self.meta()
                };
                let fun = self.check(f, &arrow(domain, range.clone()))?;
                skip = 1;
                (fun.app(v), range)
            }
            _ => self.judge(f, None)?,
        };
        for arg in args.iter().skip(skip) {
            let Pi(Mode::Explicit, i, _, a, b) = self.nf(&result.1) else {
                return Err(self.error(arg, format!("not a function: {}", result.1)));
            };
            let x = self.check(arg, &a)?;
            let ty = b.subst(i, &x);
            result = self.instantiate(result.0.app(x), ty, &mut obligations);
        }
        if let Some(want) = expected
            && !self.unify(&result.1, want)
        {
            return Err(self.mismatch(e, want, &result.1));
        }
        self.discharge(&obligations, e)?;
        Ok(result)
    }
    fn special(
        &mut self,
        e: &Expr,
        n: &str,
        args: &[&Expr],
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        Ok(match (n, args) {
            ("Sigma", [a, p]) => {
                let a = self.form(a)?;
                if self.large(&a) {
                    return Err(self.error(e, "Sigma requires a small domain"));
                }
                let E::Lambda(name, hint, body) = &p.kind else {
                    return Err(self.error(p, "Sigma needs a type family lambda"));
                };
                if let Some(t) = hint {
                    let t = self.form(t)?;
                    if !self.unify(&a, &t) {
                        return Err(self.error(p, "wrong Sigma domain"));
                    }
                }
                let id = self.id();
                self.bind(
                    name,
                    a.clone(),
                    Local(id, name.clone()),
                    binder(p, name),
                    false,
                );
                let b = self.form(body)?;
                if self.large(&b) {
                    return Err(self.error(body, "Sigma requires a small range"));
                }
                (
                    call("Sigma", [a, Lam(id, name.clone(), Box::new(b))]),
                    c("Type"),
                )
            }
            ("Pair", [x, _]) | ("certify", [x]) => {
                let Some(("Sigma", [a, p])) = expected.map(Term::named) else {
                    return Err(self.error(e, "pair needs an expected Sigma type"));
                };
                let x = self.check(x, a)?;
                let target = self.nf(&p.clone().app(x.clone()));
                let y = if n == "Pair" {
                    self.check(args[1], &target)?
                } else {
                    self.discharge(&[target], e)?;
                    c("#proof")
                };
                (call("Pair", [x, y]), expected.unwrap().clone())
            }
            ("fst" | "snd", [pair]) => {
                let (v, ty) = self.judge(pair, None)?;
                let ty = self.nf(&ty);
                let ("Sigma", [a, p]) = ty.named() else {
                    return Err(self.error(pair, "expected a dependent pair"));
                };
                let t = if n == "fst" {
                    a.clone()
                } else {
                    p.clone().app(call("fst", [v.clone()]))
                };
                (call(n, [v]), self.nf(&t))
            }
            _ => return self.package_op(e, n, args),
        })
    }
}
fn binder(e: &Expr, n: &str) -> Option<Span> {
    if n.is_empty() { None } else { e.binder.clone() }
}
