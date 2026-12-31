use super::*;
use naktam_syntax::LambdaBinder;

mod demand;
use demand::Goal;
mod unify;

// Consume explicit and automatic arguments in the same source order. Proof
// obligations wait for the remaining arguments to constrain their goals.
#[derive(Default)]
pub(super) struct Arguments<'a> {
    rest: &'a [&'a Expr],
    preserve_tail: bool,
    pub proofs: Vec<(Id, Term)>,
    pub indexed: Vec<Id>,
    pub span: Option<Span>,
    pub origin: dictionary::Origin,
}

// Independent arguments may be checked out of order, but the executable
// application is always assembled in source order (including implicits).
enum Argument<'a> {
    Ready(Term),
    Later(&'a Expr, Term),
}

// Rendering is one-way. Leave a real application for replay rather than
// making Store definitionally equal to Text during conversion.
fn renders_store(actual: &Term, expected: &Term) -> bool {
    actual.is_artifact() && matches!(expected.named(), ("Text", []))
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
        while let (
            E::Lambda(Mode::Explicit, _, annotation, body),
            Pi(Mode::Explicit, _, _, domain, rest),
        ) = (&expr.kind, result)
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
        let (value, ty) = self.family_type(e)?;
        let sort = self.nf(&ty);
        if !matches!(sort.named(), ("Type" | "Prop" | "#Kind", [])) {
            return Err(self.error(e, format!("expected a type, found {ty}")));
        }
        Ok((self.zonk(&value), sort))
    }
    pub(super) fn check(&mut self, e: &Expr, ty: &Term) -> Result<Term> {
        self.judge(e, Some(ty)).map(|j| j.0)
    }
    fn source_name<'a>(&self, e: &'a Expr, global: &'a str) -> &'a str {
        e.local_candidate
            .as_deref()
            .filter(|name| self.locals.iter().rev().any(|b| b.name == *name))
            .unwrap_or(global)
    }
    pub(super) fn judge(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        let mark = self.locals.len();
        let goal = expected.map(|t| Goal::new(self, e, t));
        let result = self.infer(e, goal.as_ref());
        self.truncate_locals(mark);
        let (mut v, mut ty) = result?;
        if ty.is_artifact()
            && goal
                .as_ref()
                .is_some_and(|g| renders_store(&ty, g.force(self)))
        {
            v = call("#nix.render", [v]);
            ty = c("Text");
        }
        // Use the original goal, before compatibility simplification has
        // removed the operation that a checked arithmetic theorem proves.
        let mut witnessed = false;
        if let Certificate(id) = v
            && self.proof_terms.get(&id) == Some(&c("#proof"))
            && let Some(goal) = expected
            && matches!(goal.named(), ("=", [Const(n), _, _]) if n == "Nat" || n == "Bool")
            && let Some(proof) = self.law_witness(&self.nf(goal))
        {
            self.proof_terms.remove(&id);
            v = proof;
            witnessed = true;
        }
        // Inference may already have returned the exact unsimplified type.
        // Comparing it only with the simplified goal can force one side of
        // a bounded computation twice and reject even identical judgments.
        let agreed = goal.as_ref().is_some_and(|g| g.agrees(self, &ty));
        if let Some(g) = &goal
            && !agreed
            && !self.unify(&ty, g.force(self))
        {
            return Err(self.mismatch(e, g.original, &ty));
        }
        let mut ty = self.zonk(&ty);
        if !witnessed
            && !agreed
            && let Some(want) = expected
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
                self.find(self.source_name(e, n))
                    .and_then(|b| b.span.clone())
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
    // Keep let sharing. Every arrow suspends the entire suffix, including
    // its ordinary lets. No computation result is a definitional let value.
    fn block(
        &mut self,
        fields: &[naktam_syntax::BlockBinding],
        last: &Expr,
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        use naktam_syntax::BindingKind;
        let mut frames = Vec::new();
        let computation = fields
            .iter()
            .any(|b| b.kind == BindingKind::Monadic)
            .then(|| {
                let m = self.implicit(&arrow(c("Type"), c("Type")));
                let b = self.implicit(&c("Type"));
                let target = m.clone().app(b.clone());
                if let Some(want) = expected
                    && self.constructor_parts(&self.zonk(want)).is_some()
                {
                    self.unify(&target, want);
                }
                (m, b, target)
            });
        for binding in fields {
            let ann = binding
                .annotation
                .as_ref()
                .map(|t| self.form(t))
                .transpose()?;
            let (v, ty, method) = if binding.kind == BindingKind::Value {
                let (v, ty) = if let Some(t) = ann {
                    (self.check(&binding.value, &t)?.annotated(t.clone()), t)
                } else {
                    self.judge(&binding.value, None)?
                };
                (v, ty, None)
            } else {
                let (m, _, _) = computation.as_ref().expect("monadic block");
                let a = ann.unwrap_or_else(|| self.implicit(&c("Type")));
                let want = m.clone().app(a.clone());
                let value = self.check(&binding.value, &want).map_err(|mut d| {
                    // Only a mismatch on the whole RHS implicates the bind.
                    // Preserve errors in arguments of an otherwise valid call.
                    if d.span == binding.value.span && d.message.starts_with("Type mismatch") {
                        d.message = format!("`<-` expects a computation with the same constructor and result annotation: {}", d.message);
                    }
                    d
                })?;
                let dict = self.dictionary_slot(
                    call("Monad", [m.clone()]),
                    Some(binding.operator_span.clone()),
                    dictionary::Origin::Arrow,
                );
                (value, self.zonk(&a), Some(dict))
            };
            let id = self.id();
            let name = if binding.binds_name() {
                binding.name.clone()
            } else {
                String::new()
            };
            if method.is_none() {
                self.let_values.insert(id, v.clone());
                if binding.annotation.is_some()
                    && self
                        .dictionaries
                        .candidate_head(&ty, Bodies::new(self))
                        .is_some()
                {
                    self.dictionaries.local(id);
                }
            }
            if binding.binds_name() {
                self.bind(
                    &name,
                    ty.clone(),
                    Local(id, name.clone()),
                    Some(binding.name_span.clone()),
                    false,
                );
            }
            frames.push((id, name, v, ty, method));
        }
        let target = computation.as_ref().map(|(_, _, target)| target);
        let (mut body, mut ty) = self.judge(last, target.or(expected)).map_err(|mut d| {
            if computation.is_some() && d.span == last.span && d.message.starts_with("Type mismatch") {
                d.message += "; a monadic block must end in the same computation; use explicit `pure` for a value";
            }
            d
        })?;
        for (id, name, v, a, method) in frames.into_iter().rev() {
            let lambda = Lam(id, name, Box::new(body));
            if let (Some(dict), Some((m, b, result))) = (method, &computation) {
                body = call("monadBind", [m.clone(), dict, a, b.clone(), v, lambda]);
                ty = result.clone();
            } else {
                ty = self.subst(&ty, id, &v);
                body = lambda.app(v);
            }
        }
        Ok((body, ty))
    }
    // Dictionary arguments are computational (Implicit) in replay, but
    // their source marker is the same as for automatic proofs.
    fn source_mode(&self, mode: &Mode, id: Id) -> Mode {
        if self.dictionaries.binders.contains_key(&id) {
            Mode::Evidence
        } else {
            mode.clone()
        }
    }
    fn check_marker(&self, e: &Expr, got: &Mode, mode: &Mode, id: Id) -> Result<()> {
        let expected = self.source_mode(mode, id);
        if *got == expected {
            return Ok(());
        }
        Err(self.error(
            e,
            match expected {
                Mode::Explicit => "expected an ordinary parameter at this position",
                Mode::Implicit => "expected @{...} for the next implicit parameter",
                Mode::Evidence => "expected ?{...} for the next automatic parameter",
            },
        ))
    }
    fn binder_mode(
        &mut self,
        e: &Expr,
        mode: &Mode,
        id: Id,
        name: &str,
        domain: &Term,
        sort: &Term,
    ) -> Result<Mode> {
        if *mode != Mode::Evidence || *sort == c("Prop") {
            return Ok(mode.clone());
        }
        if self.interface_key(domain).is_none() {
            return Err(self.error(
                e,
                "automatic requirement must be a proposition or a named record interface or user-defined inductive type",
            ));
        }
        self.dictionaries.binders.insert(id, binder(e, name));
        self.dictionaries.local(id);
        Ok(Mode::Implicit)
    }
    fn infer(&mut self, e: &Expr, goal: Option<&Goal<'_>>) -> Result<Judgment> {
        let expected = goal.map(Goal::shape);
        if let Some(Pi(mode @ (Mode::Implicit | Mode::Evidence), i, n, a, b)) = expected
            && !matches!(e.kind, E::Lambda(Mode::Implicit | Mode::Evidence, ..))
        {
            let id = self.id();
            let value = Local(id, n.clone());
            let span = self.dictionaries.binders.get(i).cloned();
            if span.is_some() {
                self.dictionaries.local(id);
            }
            self.bind(
                n,
                *a.clone(),
                value.clone(),
                span.flatten(),
                *mode == Mode::Evidence,
            );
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
            E::Var(_) if self.is_evidence(e) => {
                let goal =
                    expected.ok_or_else(|| self.error(e, "evidence needs an expected type"))?;
                let mut args = Arguments {
                    span: e.span.clone(),
                    ..Default::default()
                };
                let term = self.evidence_argument(goal, &mut args);
                self.discharge(&args, e)?;
                (term, goal.clone())
            }
            E::Var(n) if n == "Refl" && self.find(n).is_none() => {
                let goal =
                    expected.ok_or_else(|| self.error(e, "Refl needs an expected proposition"))?;
                // Refl identifies its two endpoints. Link bare inference
                // variables before checking later arguments (cast Refl x),
                // but never invert a function or use a local equality here.
                if let ("=", [_, x, y]) = goal.named()
                    && (matches!(x, Meta(_)) || matches!(y, Meta(_)))
                {
                    self.unify(x, y);
                }
                let id = self.require_refl(goal, e)?;
                (Certificate(id), goal.clone())
            }
            E::Var(_) | E::App(..) => return self.application(e, goal),
            E::Pi(mode, name, a, b) => {
                let (ty, sort) = self.family_type(a)?;
                let sort = self.nf(&sort);
                if !matches!(sort.named(), ("Type" | "Prop" | "#Kind", [])) {
                    return Err(self.error(a, "expected a type"));
                }
                let id = self.id();
                let mode = self.binder_mode(e, mode, id, name, &ty, &sort)?;
                self.bind(
                    name,
                    ty.clone(),
                    Local(id, name.clone()),
                    binder(e, name),
                    mode == Mode::Evidence,
                );
                let (rest, k) = self.family_type(b)?;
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
                    Pi(mode, id, name.clone(), Box::new(ty), Box::new(rest)),
                    universe,
                )
            }
            E::Lambda(marker, param, ann, body) => {
                let annotation = ann.as_ref().map(|a| self.formation(a)).transpose()?;
                let id = self.id();
                let name = match param {
                    LambdaBinder::Name(n) if *marker == Mode::Explicit || n != "_" => n.as_str(),
                    _ => "",
                };
                let var = Local(id, name.into());
                let (mode, domain, target) = if let Some(Pi(mode, j, _, a, b)) = expected {
                    self.check_marker(e, marker, mode, *j)?;
                    if let Some((domain, _)) = annotation
                        && !self.unify(&domain, a)
                    {
                        return Err(self.error(
                            e,
                            format!("Type mismatch: expected parameter {a}, found {domain}"),
                        ));
                    }
                    if self.dictionaries.binders.contains_key(j) {
                        self.dictionaries.binders.insert(id, binder(e, name));
                        self.dictionaries.local(id);
                    }
                    (mode.clone(), *a.clone(), Some(self.subst(b, *j, &var)))
                } else if let Some((domain, sort)) = annotation {
                    let mode = self.binder_mode(e, marker, id, name, &domain, &sort)?;
                    (mode, domain, None)
                } else if *marker == Mode::Explicit {
                    (Mode::Explicit, self.meta(), None)
                } else {
                    return Err(self.error(
                        e,
                        "hidden lambda needs a parameter annotation or an expected function type",
                    ));
                };
                self.bind(
                    name,
                    domain.clone(),
                    var.clone(),
                    binder(e, name),
                    mode == Mode::Evidence,
                );
                if let LambdaBinder::Record(pat) = param {
                    self.bind_fields(&var, &domain, pat, &mut BTreeSet::new())?;
                }
                let (value, ty) = if name == "#inputs"
                    && matches!(&body.kind, E::Block(fields, _) if fields.len() > 1)
                    && let (records::GADT_ROW, [keys, layout]) = domain.named()
                    && layout.named().0 == "#product.Fork"
                {
                    self.input_block(var, keys, layout, body, target.as_ref())?
                } else {
                    self.judge(body, target.as_ref())?
                };
                (
                    Lam(id, name.into(), Box::new(value)),
                    Pi(mode, id, name.into(), Box::new(domain), Box::new(ty)),
                )
            }
            E::Match(arms) => return self.matching(e, arms, expected),
            E::Selection(..) => return Err(self.error(e, "unexpected hidden argument")),
            E::Block(fields, last) => {
                self.dictionaries.depth += 1;
                let result = self.block(fields, last, expected);
                self.dictionaries.depth -= 1;
                return result;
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
            E::Field(_, k) if k == "_===_" => {
                return Err(self.error(e, "logical equality `_===_` cannot be a record method"));
            }
            E::Field(r, k) => return self.project(e, r, k),
            E::Lookup(r, k) => {
                let map = self.judge(r, None)?;
                if self.simplify(&map.1).named().0 != "KnownMap" {
                    return Err(self.error(r, "lookup expects a package set or known map"));
                }
                let key = self.check(k, &c("Text"))?;
                self.map_read(e, "#map.lookup", map, key)?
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
        // A solved implicit argument can mention the alias's lambda binder.
        // Substitute through its solution before beta reduction drops the binder.
        let exposed = self.expose_alias(&self.zonk(&ty));
        if matches!(exposed, Pi(..)) {
            return exposed;
        }
        let reduced = self.nf(&exposed);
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
                (Const(n), _) if let Some(body) = Bodies::new(self).get(n) => (body.clone(), args),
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
        call: &mut Arguments<'_>,
    ) -> Result<Judgment> {
        let mut args = vec![];
        let ty = self.insert_arguments(ty, call, |x| args.push(x))?;
        Ok((args.into_iter().fold(v, Term::app), ty))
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
        self.apply_operation(e, (c(name), self.globals[name].ty.clone()), args)
    }
    pub(super) fn apply_operation(
        &mut self,
        e: &Expr,
        (head, signature): Judgment,
        args: impl IntoIterator<Item = Judgment>,
    ) -> Result<Judgment> {
        let mut call = Arguments {
            span: e.span.clone(),
            ..Default::default()
        };
        let mut operation = self.instantiate(head, signature, &mut call)?;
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
            operation = self.instantiate(f.app(value), result, &mut call)?;
        }
        self.discharge(&call, e)?;
        self.infer_indexed_result(&operation.1, &call.indexed)?;
        Ok(operation)
    }
    fn insert_arguments(
        &mut self,
        ty: Term,
        call: &mut Arguments<'_>,
        mut emit: impl FnMut(Term),
    ) -> Result<Term> {
        // Reveal aliases only when they hide inferred arguments. In
        // particular, a State result must retain its named constructor.
        let expose_hidden = |env: &Self, ty: Term| {
            if matches!(ty, Pi(..)) || demand::no_hidden(env, &ty) {
                return ty;
            }
            let exposed = env.expose_alias(&ty);
            if matches!(exposed, Pi(Mode::Implicit | Mode::Evidence, ..)) {
                exposed
            } else {
                ty
            }
        };
        let mut ty = expose_hidden(self, ty);
        while let Pi(mode @ (Mode::Implicit | Mode::Evidence), i, name, a, b) = ty {
            // A specialization such as `first @{Nat}` can be bound and
            // reused polymorphically. An ordinary argument or expected
            // monomorphic type resumes insertion instead.
            let mut specialized = false;
            let arg = if let [arg, rest @ ..] = call.rest
                && let E::Selection(marker, value) = &arg.kind
            {
                self.check_marker(arg, marker, &mode, i)?;
                specialized = rest.is_empty() && call.preserve_tail;
                call.rest = rest;
                if *marker == Mode::Evidence && self.is_evidence(value) {
                    self.evidence_argument(&a, call)
                } else {
                    self.check(value, &a)?
                }
            } else if self.source_mode(&mode, i) == Mode::Implicit {
                let arg = self.implicit(&a);
                if let Meta(id) = arg
                    && !self.builtin
                    && !name.is_empty()
                {
                    self.implicit_origins.insert(id, (name, *a));
                }
                arg
            } else {
                self.evidence_argument(&a, call)
            };
            ty = expose_hidden(self, self.subst(&b, i, &arg));
            emit(arg);
            if specialized {
                break;
            }
        }
        Ok(ty)
    }

    // Retain the callback telescope until lowering. The head may be a
    // local function, and later arguments may still solve domain metas.
    fn check_argument(&mut self, e: &Expr, ty: &Term) -> Result<Term> {
        if let Meta(id) = ty
            && matches!(e.kind, E::Record(false, _))
            && !self.solutions.contains_key(id)
            && let Some((base, target, deep)) = self.dictionaries.configuration(*id)
            && let Some(hint) =
                self.partial_schema(e, base.map(|b| self.nf(b)).as_ref(), &self.nf(target), deep)?
            && !self.unify(ty, &hint)
        {
            return Err(self.mismatch(e, ty, &hint));
        }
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
        // A direct family parameter also takes precedence over a pointwise
        // constraint from a callback: q and (x => q x) need not convert.
        for direct in [true, false] {
            if direct && self.predicate_metas.is_empty() {
                continue;
            }
            for arg in args.iter_mut() {
                if let Argument::Later(e, ty) = arg
                    && (!direct || self.has_predicate_parameter(ty))
                    && !matches!(e.kind, E::Lambda(..) | E::Match(_) | E::Hole)
                    && !matches!(&spine(e).0.kind, E::Var(n) if matches!(n.as_str(), "Pair" | "certify") && self.find(n).is_none())
                {
                    *arg = Argument::Ready(self.check_argument(e, ty)?);
                }
            }
        }
        Ok(())
    }

    fn has_predicate_parameter(&self, ty: &Term) -> bool {
        let (family, params) = ty.named();
        self.families.contains_key(family)
            && params
                .iter()
                .any(|t| matches!(t, Meta(i) if self.predicate_metas.contains(i)))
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
    // The kernel relation must always include the carrier and both endpoints
    // (even when the endpoints erase to proofs). Eta-expand missing arguments.
    fn equality_application(
        &mut self,
        f: &Expr,
        name: &str,
        args: &[&Expr],
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        let (domain, args) = match args {
            [arg, rest @ ..] if let E::Selection(Mode::Implicit, ty) = &arg.kind => {
                (Some(self.form(ty)?), rest)
            }
            _ => (None, args),
        };
        if let Some(extra) = args.get(2) {
            return Err(self.error(extra, "equality expects two arguments"));
        }
        let mut endpoints = vec![];
        let ty = if let Some(ty) = domain {
            ty
        } else if let Some(arg) = args.first() {
            let (x, ty) = self.judge(arg, None)?;
            endpoints.push(x);
            ty
        } else if let Some(Pi(Mode::Explicit, _, _, domain, _)) = expected {
            *domain.clone()
        } else {
            return Err(self.error(
                f,
                "equality needs an operand type; supply @{T} or a signature",
            ));
        };
        for arg in &args[endpoints.len()..] {
            endpoints.push(self.check(arg, &ty)?);
        }
        let mut missing = vec![];
        for n in &["x", "y"][endpoints.len()..] {
            let i = self.id();
            endpoints.push(Local(i, (*n).into()));
            missing.push((i, *n));
        }
        let mut result = c(if name == "_===_" { "Prop" } else { "Bool" });
        if !self.builtin
            && !args.is_empty()
            && let Some(span) = &f.span
        {
            self.record(
                span.clone(),
                &arrow(ty.clone(), arrow(ty.clone(), result.clone())),
                None,
            );
        }
        let head = if name == "_===_" {
            c("=").app(ty.clone())
        } else {
            self.comparison(&self.simplify(&ty)).ok_or_else(|| {
                self.error(f, "computational equality is not defined at this type")
            })?
        };
        let mut term = endpoints.into_iter().fold(head, Term::app);
        if name == "_!=_" {
            term = c("#cmp.not").app(term);
        }
        for (id, n) in missing.into_iter().rev() {
            term = Lam(id, n.into(), Box::new(term));
            result = arrow(ty.clone(), result);
        }
        Ok((term, result))
    }
    fn application(&mut self, e: &Expr, goal: Option<&Goal<'_>>) -> Result<Judgment> {
        let expected = goal.map(Goal::shape);
        let (f, args) = spine(e);
        let mut call = Arguments {
            rest: &args,
            preserve_tail: expected.is_none(),
            span: f.span.clone(),
            ..Default::default()
        };
        let function = match &f.kind {
            E::Var(n) if matches!(n.as_str(), "Pair" | "certify") && self.find(n).is_none() => {
                let pair =
                    expected.ok_or_else(|| self.error(e, "pair needs an expected Sigma type"))?;
                // A unary alias can be retained as a constructor for inference.
                // Expose its Sigma head for overload selection, not unification.
                self.pair_operation(n, &self.expose_alias(pair), e)?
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
                call.rest = &args[1..];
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
                let n = self.source_name(f, n);
                let prelude = n.strip_prefix("#prelude.").unwrap_or(n);
                if EQUALITIES.contains(&prelude) && self.find(n).is_none() {
                    return self.equality_application(f, prelude, &args, expected);
                }
                if n == "#subst" {
                    return self.substitution(e, &args);
                }
                if special(n) && self.find(n).is_none() {
                    return self.special(e, n, &args);
                }
                // The checked prelude itself uses the concrete Build primitives.
                // Local bindings and qualified calls are never redirected.
                let redirect = || !self.builtin && !self.locals.iter().rev().any(|b| b.name == n);
                let lookup = match n {
                    "pure" if redirect() => "monadPure",
                    "bind" if redirect() => "monadBind",
                    _ => n,
                };
                let binding = self.find(lookup).cloned().ok_or_else(|| {
                    match naktam_syntax::operator::by_identifier(n) {
                        Some(op) => self.error(
                            f,
                            format!(
                                "Unknown identifier `{n}`; define or import it to use `{}`",
                                op.symbol
                            ),
                        ),
                        None => self.error(f, format!("Unknown identifier `{n}`")),
                    }
                })?;
                if lookup != n {
                    call.origin = dictionary::Origin::Legacy;
                }
                let function = self.instantiate(binding.value, binding.ty, &mut call)?;
                if !args.is_empty()
                    && !self.builtin
                    && let Some(span) = &f.span
                {
                    // Deferred hover entries are zonked after the operands
                    // determine the implicit types and dictionaries.
                    self.record(span.clone(), &function.1, binding.span);
                }
                function
            }
            E::Match(_) | E::Lambda(Mode::Explicit, _, None, _) if !args.is_empty() => {
                let (v, domain) = self.judge(args[0], None)?;
                let range = if args.len() == 1 {
                    expected.cloned().unwrap_or_else(|| self.meta())
                } else {
                    self.meta()
                };
                let ty = arrow(domain, range.clone());
                let fun = self.check(f, &ty)?.annotated(ty);
                call.rest = &args[1..];
                (fun.app(v), range)
            }
            _ => {
                let (v, ty) = self.judge(f, None)?;
                self.instantiate(v, ty, &mut call)?
            }
        };
        let site = match (&function.0, args.as_slice()) {
            (Const(n), [_, divisor, ..]) if n == "divide" => *divisor,
            _ => e,
        };
        self.apply_arguments(site, goal, function, call)
    }

    fn apply_arguments(
        &mut self,
        e: &Expr,
        goal: Option<&Goal<'_>>,
        (mut head, mut ty): Judgment,
        mut call: Arguments<'_>,
    ) -> Result<Judgment> {
        let mut plan = vec![];
        while let [arg, rest @ ..] = call.rest {
            if let E::Selection(marker, _) = &arg.kind {
                let msg = if *marker == Mode::Implicit {
                    "no implicit parameter at this position"
                } else {
                    "no automatic parameter at this position"
                };
                return Err(self.error(arg, msg));
            }
            call.rest = rest;
            let mut fun = self.expose_function(ty);
            if !matches!(fun, Pi(..)) && !plan.is_empty() {
                // A previous argument may itself determine a function-valued
                // result (e.g. a fold followed by another application).
                head = self.finish_arguments(head, &mut plan)?;
                self.infer_indexed_result(&fun, &call.indexed)?;
                fun = self.expose_function(fun);
            }
            if !matches!(fun, Pi(..)) {
                // A theorem can expose an arrow, but it cannot silently
                // change the type of the function being applied.
                let exposed = self.simplify(&fun);
                if matches!(exposed, Pi(..))
                    && let Some(f) = self.transport_laws(&head, &fun, &exposed)
                {
                    (head, fun) = self.instantiate(f, exposed, &mut call)?;
                }
            }
            let Pi(Mode::Explicit, i, _, a, b) = fun else {
                return Err(self.error(arg, format!("not a function: {fun}")));
            };
            // A dependent argument must be available for substitution before
            // we inspect the rest of the telescope. Never guess its value.
            // Occurrence only affects scheduling when the domain is still
            // unknown. Don't walk the remaining telescope just to decide
            // to check an already determined argument now.
            let unknown = a.metas();
            let rest = if unknown && (i == 0 || !b.any(&|t| matches!(t, Local(j, _) if *j == i))) {
                plan.push(Argument::Later(arg, *a));
                *b
            } else {
                if unknown {
                    self.check_data(&mut plan)?;
                }
                let x = self.check_argument(arg, &a)?;
                // Anonymous arrows have no substitution target. Keep the
                // owned range instead of making the identity substitution.
                let rest = if i == 0 { *b } else { self.subst(&b, i, &x) };
                plan.push(Argument::Ready(x));
                rest
            };
            // A partial application can leave a dictionary dependent on the
            // next operand. Keep its telescope until that operand is supplied.
            if call.preserve_tail
                && call.rest.is_empty()
                && let Pi(Mode::Implicit, param, _, _, tail) = &rest
            {
                let mut next = tail.as_ref();
                let mut needs_param = false;
                while let Pi(mode @ (Mode::Implicit | Mode::Evidence), id, _, domain, body) = next {
                    needs_param |=
                        self.source_mode(mode, *id) == Mode::Evidence && domain.free(*param);
                    next = body;
                }
                if needs_param
                    && matches!(next, Pi(Mode::Explicit, _, _, domain, _) if domain.free(*param))
                {
                    ty = rest;
                    break;
                }
            }
            ty = self.insert_arguments(rest, &mut call, |x| plan.push(Argument::Ready(x)))?;
        }
        // Direct parameters of a known data type can include predicates
        // (e.g. the second parameter of Sigma), not only small types.
        // Don't try to invert a computed result such as `f x === f y`:
        // proof arguments may still be needed to determine x and y.
        if let Some(g) = goal
            && ty.metas()
            && let result = self.zonk(&ty)
            && result.metas()
        {
            let want = g.force(self);
            // A bare result parameter becomes an argument in the replayed
            // term. Prefer the actual goal: simplifying a predicate alias
            // can use arithmetic laws that are not definitional equalities.
            if matches!(result, Meta(_)) && g.original != want {
                self.guide_result(&result, &self.zonk(g.original));
            }
            let want = self.zonk(want);
            self.guide_result(&result, &want);
            // A transparent encoding can hide the binder that determines a
            // predicate. Expose that telescope before checking proof arguments.
            if !self.predicate_metas.is_empty()
                && !matches!(result, Pi(..))
                && result.any(&|v| matches!(v, Meta(i) if self.predicate_metas.contains(i)))
                && let exposed @ Pi(..) = self.expose_alias(&result)
                && let target @ Pi(..) = self.expose_alias(&want)
            {
                self.guide_result(&exposed, &target);
            }
        }
        let value = self.finish_arguments(head, &mut plan)?;
        self.infer_indexed_result(&ty, &call.indexed)?;
        if let Some(g) = goal
            && !g.agrees(self, &ty)
            && !renders_store(&ty, g.force(self))
            && !self.unify(&ty, g.force(self))
        {
            return Err(self.mismatch(e, g.original, &ty));
        }
        self.discharge(&call, e)?;
        Ok((value, ty))
    }

    fn guide_result(&mut self, result: &Term, want: &Term) {
        if self.infer_predicate(result, want) {
            return;
        }
        if self.constructor_application(result) && !matches!(want, Meta(_)) {
            self.unify(result, want);
            return;
        }
        match (result, want) {
            (Meta(i), _) if !want.metas() && !self.solutions.contains_key(i) => {
                self.solve(*i, want);
            }
            (App(f, xs), App(g, ys))
                if f == g
                    && xs.len() == ys.len()
                    && matches!(&**f, Const(n) if n == "KnownMap" || self.families.contains_key(n)) =>
            {
                for (x, y) in xs.iter().zip(ys) {
                    self.guide_result(x, y);
                }
            }
            (Pi(m, i, _, a, b), Pi(n, j, _, x, y)) if m == n => {
                self.guide_result(a, x);
                if *i == 0 && *j == 0 {
                    return self.guide_result(b, y);
                }
                // Preserve typed arguments even under a dependent callback.
                // The fresh rigid is outside every existing meta's scope.
                self.compare_ranges(*i, b, *j, y, Self::guide_result);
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
                let E::Lambda(Mode::Explicit, LambdaBinder::Name(name), hint, body) = &p.kind
                else {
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
        ensure!(
            Bodies::new(self).contains(name),
            "missing comparator `{name}`"
        );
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
        let ty = call("List", [call("Maybe", [c("Text")])]);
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

#[cfg(test)]
mod conversion_tests {
    use super::*;

    #[test]
    fn infer_the_original_predicate_of_a_decision() {
        let p = bundled(
            r#"Choice : Prop -> Type
Choice ::= p => { Chosen : p -> Choice p; }
holds : Nat -> Prop
holds = x => x === x
choose : (n : Nat) -> Choice (holds n)
choose = n => Chosen Refl
accept : @{p : Prop} -> Choice p -> Bool
accept = _ => True
result = accept (choose 1)"#,
        )
        .unwrap();
        let mut s = PRELUDE.with(Checker::prelude_context);
        s.builtin = false;
        s.elaborate(&p);
        assert!(s.report.errors.is_empty(), "{:?}", s.report.errors);
        assert!(
            Bodies::new(&s.state)
                .require("result")
                .references_global("holds")
        );
        PRELUDE
            .with(Checker::kernel)
            .recheck(&s.submission(&p))
            .unwrap();
    }

    #[test]
    fn identical_named_result_does_not_demand_the_computation_twice() {
        let src = r#"twice : (Nat -> Nat) -> Nat -> Nat
twice = f => x => f (f x)
agrees : Nat -> Prop
agrees = n => n === n
proof : (n : Nat) -> agrees n
proof = n => Refl
large : Nat
large = (foldNat ((x : Nat) => x) (i => twice) 12) 4
special : agrees large
special = proof large"#;
        verify(bundled(src).unwrap()).unwrap();
        let invalid = src.replace("special : agrees large", "special : large === 5");
        assert!(verify(bundled(&invalid).unwrap()).is_err());
    }
}
