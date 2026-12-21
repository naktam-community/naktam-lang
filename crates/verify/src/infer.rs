use super::*;

mod unify;

// Independent arguments may be checked out of order, but the executable
// application is always assembled in source order (including implicits).
enum Argument<'a> {
    Ready(Term),
    Later(&'a Expr, Term),
}

// Rendering is one-way. Leave a real application for replay rather than
// making Store definitionally equal to Text during conversion.
fn renders_store(actual: &Term, expected: &Term) -> bool {
    matches!(
        (actual.named(), expected.named()),
        (("Store", []), ("Text", []))
    )
}

impl Checker {
    // Only abstract unknown domains of leading unannotated parameters. A
    // missing index, proof, or element type in the result is not a parameter.
    pub(super) fn generalize(
        &mut self,
        e: &Expr,
        mut value: Term,
        mut ty: Term,
        info_start: usize,
    ) -> Judgment {
        let mut params = vec![];
        let (mut expr, mut result) = (e, &ty);
        while let (E::Lambda(_, annotation, body), Pi(Mode::Explicit, _, _, domain, rest)) =
            (&expr.kind, result)
        {
            if annotation.is_none()
                && let Meta(i) = **domain
                && !params.contains(&i)
            {
                params.push(i);
            }
            (expr, result) = (body, rest);
        }
        if params.is_empty() {
            return (value, ty);
        }
        // Abstraction is not a unification solution: the new locals are
        // scoped only under the implicit binders added to this definition.
        let mut vars = BTreeMap::new();
        let mut names = ('a'..='z')
            .map(|c| c.to_string())
            .chain((1..).map(|i| format!("a{i}")))
            .filter(|name| !ty.any(&|t| matches!(t, Pi(_, _, n, ..) | Const(n) if n == name)));
        for &i in &params {
            vars.insert(i, (self.id(), names.next().unwrap()));
        }
        fn abstract_types(t: &Term, vars: &BTreeMap<Id, (Id, String)>) -> Term {
            match t {
                Meta(i) if vars.contains_key(i) => Local(vars[i].0, vars[i].1.clone()),
                _ => t.map_children(|child| abstract_types(child, vars)),
            }
        }
        value = abstract_types(&value, &vars);
        ty = abstract_types(&ty, &vars);
        for index in info_start..self.deferred_info.len() {
            let t = self.zonk(&self.deferred_info[index].1);
            self.deferred_info[index].1 = abstract_types(&t, &vars);
        }
        for i in params.into_iter().rev() {
            let (id, name) = vars.remove(&i).unwrap();
            value = Lam(id, name.clone(), Box::new(value));
            ty = Pi(Mode::Implicit, id, name, Box::new(c("Type")), Box::new(ty));
        }
        (value, ty)
    }

    pub(super) fn form(&mut self, e: &Expr) -> Result<Term> {
        self.formation(e).map(|(value, _)| value)
    }
    pub(super) fn formation(&mut self, e: &Expr) -> Result<Judgment> {
        let (value, ty) = self.judge(e, None)?;
        let sort = self.nf(&ty);
        if !matches!(sort.named(), ("Type" | "Prop" | "#Kind", [])) {
            return Err(self.error(e, format!("expected a type, found {ty}")));
        }
        Ok((self.zonk(&value), sort))
    }
    pub(super) fn check(&mut self, e: &Expr, ty: &Term) -> Result<Term> {
        self.judge(e, Some(ty)).map(|j| j.0)
    }
    pub(super) fn mismatch(&self, e: &Expr, expected: &Term, actual: &Term) -> Diagnostic {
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
        // A visible binder already exposes its domain. Keep that domain
        // typed: it may later supply an implicit argument for an operation.
        let original = expected;
        let expected = expected.map(|t| {
            if matches!(t, Pi(..)) {
                self.zonk(t)
            } else {
                self.simplify(t)
            }
        });
        let result = self.infer(e, expected.as_ref());
        self.locals.truncate(mark);
        let (mut v, mut ty) = result?;
        if expected
            .as_ref()
            .is_some_and(|want| renders_store(&ty, want))
        {
            v = call("#nix.render", [v]);
            ty = c("Text");
        }
        // Use the original goal, before compatibility simplification has
        // removed the operation that a checked arithmetic theorem proves.
        let mut witnessed = false;
        if let Certificate(id) = v
            && self.proof_terms.get(&id) == Some(&c("#proof"))
            && let Some(goal) = original
            && matches!(goal.named(), ("=", [Const(n), _, _]) if n == "Nat" || n == "Bool")
            && let Some(proof) = self.law_witness(&self.nf(goal))
        {
            self.proof_terms.remove(&id);
            v = proof;
            witnessed = true;
        }
        if let Some(want) = &expected
            && !self.unify(&ty, want)
        {
            return Err(self.mismatch(e, want, &ty));
        }
        let mut ty = self.zonk(&ty);
        if !witnessed
            && let Some(want) = original
            && let Some(transport) = self.transport_laws(&v, &ty, &self.zonk(want))
        {
            v = transport;
            ty = self.zonk(want);
        }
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
        // Retain types that cannot be reconstructed from a bare lambda or
        // list literal when a core consumer has no expected type.
        let v = match &v {
            Lam(..) | List(_) if expected.is_none() => v.annotated(ty.clone()),
            List(xs) if xs.is_empty() => v.annotated(ty.clone()),
            _ => v,
        };
        Ok((v, ty))
    }
    fn infer(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        if let Some(Pi(mode @ (Mode::Implicit | Mode::Evidence), i, n, a, b)) = expected {
            let id = self.id();
            let value = Local(id, n.clone());
            self.bind(n, *a.clone(), value.clone(), None, *mode == Mode::Evidence);
            let body = self.check(e, &self.subst(b, *i, &value))?;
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
                    "#cmp.concat",
                    [List(
                        xs.iter()
                            .map(|x| self.check(x, &c("Text")))
                            .collect::<Result<Vec<_>>>()?,
                    )],
                ),
                c("Text"),
            ),
            E::Var(n) if (n == "evidence" || n == "Refl") && self.find(n).is_none() => {
                let goal = expected
                    .ok_or_else(|| self.error(e, format!("{n} needs an expected proposition")))?;
                // Refl identifies its two endpoints. Link bare inference
                // variables before checking later arguments (cast Refl x),
                // but never invert a function or use a local equality here.
                if n == "Refl"
                    && let ("=", [_, x, y]) = goal.named()
                    && (matches!(x, Meta(_)) || matches!(y, Meta(_)))
                {
                    self.unify(x, y);
                }
                let id = self.require(goal, n == "Refl", e)?;
                (Certificate(id), goal.clone())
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
                    Some(self.subst(b, *j, &var))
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
            E::Annotated(annotation, rhs) => {
                let ty = self.form(annotation)?;
                let value = self.check(rhs, &ty)?;
                // A let argument must synthesize a type in the kernel even
                // for a match, a pair, an empty list, or an erased proof.
                (value.annotated(ty.clone()), ty)
            }
            E::Block(fields, last) => {
                let mut lets = vec![];
                for (name, x) in fields {
                    let (v, ty) = self.judge(x, None)?;
                    let id = self.id();
                    self.let_values.insert(id, v.clone());
                    self.bind(name, ty, Local(id, name.clone()), x.binding.clone(), false);
                    lets.push((id, name, v));
                }
                let (mut body, mut ty) = self.judge(last, expected)?;
                // All uses share the same unknowns. Even the enclosing call
                // can constrain them, so check ambiguity at definition end.
                for (id, name, v) in lets.into_iter().rev() {
                    // Retain sharing in the executable term; substitute only in its dependent type.
                    ty = self.subst(&ty, id, &v);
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
                    .map(|x| self.check_argument(x, &ty))
                    .collect::<Result<_>>()?;
                (List(vs), call("List", [ty]))
            }
            E::Record(is_type, fields) => return self.record_expr(*is_type, fields, expected),
            E::Field(r, k) => return self.project(e, r, k),
            E::Lookup(r, k) => {
                let map = self.judge(r, None)?;
                if self.simplify(&map.1).named().0 != "KnownMap" {
                    return Err(self.error(r, "lookup expects a package set or known map"));
                }
                let key = self.check(k, &c("Text"))?;
                self.map_read(e, "#map.lookup", map, key)?
            }
            E::Binary(op, a, b) => {
                if matches!(op.as_str(), "===" | "==" | "!=") {
                    let (x, ty) = self.judge(a, None)?;
                    let y = self.check(b, &ty)?;
                    if op == "===" {
                        // The endpoints alone do not identify their type: all
                        // synthesized proofs, for example, erase to #proof.
                        (call("=", [ty, x, y]), c("Prop"))
                    } else {
                        let eq = self.comparison(&self.simplify(&ty)).ok_or_else(|| {
                            self.error(e, "computational equality is not defined at this type")
                        })?;
                        let test = eq.app(x).app(y);
                        (
                            if op == "!=" {
                                c("#cmp.not").app(test)
                            } else {
                                test
                            },
                            c("Bool"),
                        )
                    }
                } else {
                    // Infix syntax selects a global even when a local binding
                    // shadows its name. The ordinary telescope supplies the
                    // domains, result and any evidence (at the divisor span).
                    let name = if op == "/" { "divide" } else { op };
                    let f = self
                        .globals
                        .get(name)
                        .ok_or_else(|| self.error(e, "unknown operator"))?;
                    self.apply_arguments(b, None, (f.value.clone(), f.ty.clone()), &[a, b], vec![])?
                }
            }
        })
    }
    // Only expose the function spine here. A full normal form in a result
    // type can erase the name (and hence domain) of a stuck match. Keep
    // those applications typed until conversion actually needs to reduce.
    fn expose_function(&self, ty: Term) -> Term {
        if matches!(ty, Pi(..)) {
            return ty;
        }
        let reduced = self.nf(&ty);
        if matches!(reduced, Pi(..)) {
            reduced
        } else {
            ty
        }
    }
    // Peel type aliases without normalizing their arguments. In particular
    // Packages (keys n) must yield KnownMap Drv (keys n), not a bare stuck
    // case for which the kernel cannot synthesize a type. This only guides
    // inference: the original operand type is still checked by conversion.
    pub(super) fn expose_alias(&self, ty: &Term) -> Term {
        let mut head = ty.clone();
        for _ in 0..96 {
            let (f, args) = head.split();
            let (body, rest) = match (f, args) {
                (Const(n), _) if let Some(body) = self.defs.get(n) => (body.clone(), args),
                (Lam(id, _, body), [x, rest @ ..]) => (self.subst(body, *id, x), rest),
                _ => break,
            };
            head = rest.iter().cloned().fold(body, Term::app);
        }
        head
    }
    pub(super) fn instantiate(
        &mut self,
        v: Term,
        ty: Term,
        obligations: &mut Vec<(Id, Term)>,
    ) -> Judgment {
        let mut args = vec![];
        let ty = self.insert_arguments(ty, obligations, |x| args.push(x));
        (args.into_iter().fold(v, Term::app), ty)
    }
    // Overloaded surface forms have already synthesized their operands to
    // select an interface. Consume them once, deriving all hidden arguments
    // and evidence obligations from that interface, not the operation name.
    pub(super) fn operation(
        &mut self,
        e: &Expr,
        name: &str,
        args: impl IntoIterator<Item = Judgment>,
    ) -> Result<Judgment> {
        let mut obligations = vec![];
        let mut operation =
            self.instantiate(c(name), self.globals[name].ty.clone(), &mut obligations);
        for (value, ty) in args {
            let (f, Pi(Mode::Explicit, id, _, domain, rest)) = operation else {
                return Err(self.error(e, "invalid operation signature"));
            };
            let exposed = self.expose_alias(&ty);
            if domain.metas() {
                self.guide_result(&domain, &exposed);
            }
            if !self.unify(&domain, &exposed) {
                return Err(self.mismatch(e, &domain, &ty));
            }
            let result = self.subst(&rest, id, &value);
            operation = self.instantiate(f.app(value), result, &mut obligations);
        }
        self.discharge(&obligations, e)?;
        Ok(operation)
    }
    fn insert_arguments(
        &mut self,
        ty: Term,
        obligations: &mut Vec<(Id, Term)>,
        mut emit: impl FnMut(Term),
    ) -> Term {
        let mut ty = self.expose_function(ty);
        while let Pi(mode @ (Mode::Implicit | Mode::Evidence), i, _, a, b) = ty {
            let arg = if mode == Mode::Implicit {
                self.implicit(&a)
            } else {
                let id = self.id();
                obligations.push((id, *a));
                Certificate(id)
            };
            ty = self.expose_function(self.subst(&b, i, &arg));
            emit(arg);
        }
        ty
    }

    // Retain the callback telescope until lowering. The head may be a
    // local function, and later arguments may still solve domain metas.
    fn check_argument(&mut self, e: &Expr, ty: &Term) -> Result<Term> {
        let value = self.check(e, ty)?;
        Ok(Self::callback(value, ty))
    }

    pub(super) fn callback(value: Term, ty: &Term) -> Term {
        let mut body = &value;
        loop {
            match body {
                Lam(_, _, rest) => body = rest,
                App(f, args) if args.len() == 1 && matches!(**f, Lam(..)) => body = f,
                Case(..) => return value.annotated(ty.clone()),
                _ => return value,
            }
        }
    }

    fn check_data(&mut self, args: &mut [Argument<'_>]) -> Result<()> {
        // Check data before callbacks so `map (x => x.name) records` has
        // a concrete domain. No binder or evidence from one argument is in
        // scope in any other argument.
        for arg in args.iter_mut() {
            if let Argument::Later(e, ty) = arg
                && !matches!(e.kind, E::Lambda(..) | E::Match(_) | E::Hole)
                && !matches!(&spine(e).0.kind, E::Var(n) if matches!(n.as_str(), "Pair" | "certify") && self.find(n).is_none())
            {
                *arg = Argument::Ready(self.check_argument(e, ty)?);
            }
        }
        Ok(())
    }
    fn finish_arguments(&mut self, mut head: Term, args: &mut Vec<Argument<'_>>) -> Result<Term> {
        self.check_data(args)?;
        for arg in args.drain(..) {
            head = head.app(match arg {
                Argument::Ready(x) => x,
                Argument::Later(e, ty) => self.check_argument(e, &ty)?,
            });
        }
        Ok(head)
    }
    fn application(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        let (f, args) = spine(e);
        let mut obligations = vec![];
        let mut skip = 0;
        let function = match &f.kind {
            E::Var(n) if matches!(n.as_str(), "Pair" | "certify") && self.find(n).is_none() => {
                let pair =
                    expected.ok_or_else(|| self.error(e, "pair needs an expected Sigma type"))?;
                self.pair_operation(n, pair, e)?
            }
            E::Var(n)
                if matches!(n.as_str(), "fst" | "snd")
                    && self.find(n).is_none()
                    && !args.is_empty() =>
            {
                let (value, ty) = self.judge(args[0], None)?;
                let (op, signature) = self.pair_operation(n, &self.simplify(&ty), e)?;
                let Pi(Mode::Explicit, id, _, domain, result) = signature else {
                    return Err(self.error(e, "invalid projection signature"));
                };
                if !self.unify(&domain, &ty) {
                    return Err(self.mismatch(e, &domain, &ty));
                }
                skip = 1;
                let result = self.subst(&result, id, &value);
                // Expose a family lambda without unfolding a neutral fst
                // into a bare match whose type cannot be synthesized.
                let result = match result.split() {
                    (Lam(i, _, body), [arg]) => self.subst(body, *i, arg),
                    _ => result,
                };
                (op.app(value), result)
            }
            E::Var(n) => {
                if n == "#subst" {
                    return self.substitution(e, &args);
                }
                if special(n) && self.find(n).is_none() {
                    return self.special(e, n, &args);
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
                let ty = arrow(domain, range.clone());
                let fun = self.check(f, &ty)?.annotated(ty);
                skip = 1;
                (fun.app(v), range)
            }
            _ => self.judge(f, None)?,
        };
        self.apply_arguments(e, expected, function, &args[skip..], obligations)
    }

    fn apply_arguments(
        &mut self,
        e: &Expr,
        expected: Option<&Term>,
        (mut head, mut ty): Judgment,
        args: &[&Expr],
        mut obligations: Vec<(Id, Term)>,
    ) -> Result<Judgment> {
        let mut plan = vec![];
        for arg in args {
            let mut fun = self.expose_function(ty);
            if !matches!(fun, Pi(..)) && !plan.is_empty() {
                // A previous argument may itself determine a function-valued
                // result (e.g. a fold followed by another application).
                head = self.finish_arguments(head, &mut plan)?;
                fun = self.expose_function(fun);
            }
            if !matches!(fun, Pi(..)) {
                // A theorem can expose an arrow, but it cannot silently
                // change the type of the function being applied.
                let exposed = self.simplify(&fun);
                if matches!(exposed, Pi(..))
                    && let Some(f) = self.transport_laws(&head, &fun, &exposed)
                {
                    (head, fun) = self.instantiate(f, exposed, &mut obligations);
                }
            }
            let Pi(Mode::Explicit, i, _, a, b) = fun else {
                return Err(self.error(arg, format!("not a function: {fun}")));
            };
            // A dependent argument must be available for substitution before
            // we inspect the rest of the telescope. Never guess its value.
            let dependent = i != 0 && b.any(&|t| matches!(t, Local(j, _) if *j == i));
            let rest = if !dependent && a.metas() {
                plan.push(Argument::Later(arg, *a));
                *b
            } else {
                if dependent && a.metas() {
                    self.check_data(&mut plan)?;
                }
                let x = self.check_argument(arg, &a)?;
                let rest = self.subst(&b, i, &x);
                plan.push(Argument::Ready(x));
                rest
            };
            ty = self.insert_arguments(rest, &mut obligations, |x| plan.push(Argument::Ready(x)));
        }
        // Direct parameters of a known data type can include predicates
        // (e.g. the second parameter of Sigma), not only small types.
        // Don't try to invert a computed result such as `f x === f y`:
        // proof arguments may still be needed to determine x and y.
        if let Some(want) = expected
            && ty.metas()
        {
            self.guide_result(&self.zonk(&ty), &self.zonk(want));
        }
        let value = self.finish_arguments(head, &mut plan)?;
        if let Some(want) = expected
            && !renders_store(&ty, want)
            && !self.unify(&ty, want)
        {
            return Err(self.mismatch(e, want, &ty));
        }
        self.discharge(&obligations, e)?;
        Ok((value, ty))
    }

    fn guide_result(&mut self, result: &Term, want: &Term) {
        match (result, want) {
            (Meta(i), _) if !want.metas() && !self.solutions.contains_key(i) => {
                self.solve(*i, want);
            }
            (App(f, xs), App(g, ys))
                if f == g
                    && xs.len() == ys.len()
                    && matches!(&**f, Const(n) if matches!(n.as_str(), "Record" | "KnownMap") || self.families.contains_key(n)) =>
            {
                for (x, y) in xs.iter().zip(ys) {
                    self.guide_result(x, y);
                }
            }
            (Row(xs), Row(ys)) if xs.keys().eq(ys.keys()) => {
                for (k, x) in xs {
                    self.guide_result(x, &ys[k]);
                }
            }
            (Pi(m, i, _, a, b), Pi(n, j, _, x, y)) if m == n => {
                self.guide_result(a, x);
                if *i == 0 && *j == 0 {
                    return self.guide_result(b, y);
                }
                // Preserve typed arguments even under a dependent callback.
                // The fresh rigid is outside every existing meta's scope.
                let (b, y) = self.open_both(*i, b, *j, y);
                self.guide_result(&b, &y);
            }
            _ => (),
        }
    }
    // Only bundled libraries import this rule. Infer the carrier and endpoints
    // from the witness and the target sort from the family, never from a
    // requested conclusion. Replay checks all seven operands independently.
    fn substitution(&mut self, e: &Expr, args: &[&Expr]) -> Result<Judgment> {
        let [witness, family, value] = args else {
            return Err(self.error(e, "expected equality, family and payload"));
        };
        let (eq, ty) = self.judge(witness, None)?;
        let ty = self.nf(&ty);
        let ("=", [a, x, y]) = ty.named() else {
            return Err(self.error(witness, "expected equality"));
        };
        let (p, ty) = self.judge(family, None)?;
        let Pi(Mode::Explicit, _, _, domain, sort) = self.nf(&ty) else {
            return Err(self.error(family, "expected a family"));
        };
        if !self.defeq(&domain, a) || !matches!(sort.named(), ("Type" | "Prop", [])) {
            return Err(self.error(
                family,
                "expected a type or proposition family on the equality carrier",
            ));
        }
        let value = self.check(value, &p.clone().app(x.clone()))?;
        let goal = p.clone().app(y.clone());
        Ok((
            call(
                "#subst",
                [a.clone(), x.clone(), y.clone(), *sort, p, eq, value],
            ),
            goal,
        ))
    }

    // Resolve the surface overload using the two sorts, not the spelling of
    // the predicate. The rest of each application uses its checked signature.
    fn pair_operation(&self, op: &str, pair: &Term, e: &Expr) -> Result<Judgment> {
        let (family, params) = pair.named();
        let Some(namespace) = family
            .strip_suffix(".Sigma")
            .filter(|s| s.starts_with("#sort."))
        else {
            return Err(self.error(e, "expected a dependent pair"));
        };
        let name = format!("{namespace}.{op}");
        let Some(binding) = self.globals.get(&name) else {
            return Err(self.error(e, "certify requires a proposition-valued family"));
        };
        let mut ty = binding.ty.clone();
        for arg in params {
            let Pi(Mode::Implicit, i, _, _, body) = ty else {
                return Err(self.error(e, "invalid pair parameters"));
            };
            ty = self.subst(&body, i, arg);
        }
        Ok((call(&name, params.iter().cloned()), ty))
    }
    fn pair_sort(&mut self, e: &Expr) -> Result<(Term, &'static str)> {
        let (value, sort) = self.judge(e, None)?;
        let tag = match self.nf(&sort).named() {
            ("Type", []) => "Type",
            ("Prop", []) => "Prop",
            _ => return Err(self.error(e, "Sigma requires a small type or proposition")),
        };
        if self.large(&value) {
            return Err(self.error(e, "Sigma requires a small type or proposition"));
        }
        Ok((self.zonk(&value), tag))
    }
    fn special(&mut self, e: &Expr, n: &str, args: &[&Expr]) -> Result<Judgment> {
        Ok(match (n, args) {
            ("Sigma", [a, p]) => {
                let (a, domain) = self.pair_sort(a)?;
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
                let (b, range) = self.pair_sort(body)?;
                let family = format!("#sort.{domain}.{range}.Sigma");
                (
                    call(&family, [a, Lam(id, name.clone(), Box::new(b))]),
                    c("Type"),
                )
            }
            _ => return self.package_op(e, n, args),
        })
    }

    // Only the checked methods file supplies comparators. The workers and
    // scalar observations can have identical types but different semantics.
    pub(super) fn comparators(&self) -> anyhow::Result<Self> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut helpers = naktam_syntax::parse(include_str!("compare.nk"))?;
        let methods = naktam_syntax::parse(include_str!("comparators.nk"))?;
        let entries = declarations(&methods, Some("#cmp"));
        helpers.items.extend(methods.items);
        let mut names = declarations(&helpers, Some("#cmp"));
        names.extend(declarations(
            &naktam_syntax::parse(include_str!("scalars.nk"))?,
            Some("#cmp"),
        ));
        Resolver::new(0, names, BTreeMap::new()).items(&mut helpers)?;
        let mut checked = self.checked_library(&naktam_elab::elaborate(&helpers, vec![])?)?;
        for name in entries.into_values() {
            checked.register_comparator(&name)?;
        }
        Ok(checked)
    }

    fn register_comparator(&mut self, name: &str) -> anyhow::Result<()> {
        use Mode::{Explicit, Implicit};
        use anyhow::{bail, ensure};
        ensure!(self.defs.contains_key(name), "missing comparator `{name}`");
        let (args, result) = inductive::peel(self.globals[name].ty.clone());
        let [prefix @ .., (Explicit, .., left), (Explicit, .., right)] = args.as_slice() else {
            bail!("invalid comparator `{name}`")
        };
        let (head, params) = left.named();
        let valid = match (prefix, params) {
            ([], []) => true,
            ([(Implicit, i, _, t), (Explicit, .., cmp)], [a @ Local(j, _)]) => {
                i == j
                    && *t == c("Type")
                    && self.defeq(cmp, &arrow(a.clone(), arrow(a.clone(), c("Bool"))))
            }
            _ => false,
        };
        ensure!(
            valid && result == c("Bool") && left == right && !head.is_empty(),
            "invalid comparator `{name}`"
        );
        let key = (head.into(), params.len());
        ensure!(
            !self.hints.comparators.contains_key(&key),
            "duplicate comparator for `{head}`"
        );
        self.hints.comparators.insert(key, name.into());
        Ok(())
    }

    fn comparison(&self, ty: &Term) -> Option<Term> {
        let (head, args) = ty.named();
        let name = self.hints.comparators.get(&(head.into(), args.len()))?;
        match args {
            [] => Some(c(name)),
            [a] => Some(call(name, [a.clone(), self.comparison(a)?])),
            _ => None,
        }
    }
}

fn binder(e: &Expr, n: &str) -> Option<Span> {
    if n.is_empty() { None } else { e.binder.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_selection_uses_only_the_registered_checked_telescope() {
        let mut base = Checker::default();
        base.prelude();
        let extra = bundled("other : Text -> Text -> Bool\nother = x => y => False").unwrap();
        let mut env = base.checked_library(&extra).unwrap();
        assert_eq!(env.hints.comparators.len(), 5);
        let ty = call("List", [call("Option", [c("Text")])]);
        let selected = env.comparison(&ty).unwrap();
        assert!(selected.references_global("#cmp.text"));
        assert!(!selected.references_global("#cmp.hasPrefix"));
        assert!(env.register_comparator("other").is_err());
        assert!(env.register_comparator("#cmp.pairs").is_err());
        assert!(env.register_comparator("#cmp.not").is_err());
        assert!(env.register_comparator("#cmp.hasPrefix").is_err());
        assert_eq!(env.comparison(&ty), Some(selected));
        env.hints.comparators.remove(&("Text".into(), 0));
        assert!(env.comparison(&ty).is_none());
        env.register_comparator("other").unwrap();
        assert!(env.comparison(&ty).unwrap().references_global("other"));
    }
}
