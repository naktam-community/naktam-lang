use super::*;

pub(super) struct Obligation {
    goal: Term,
    refl: bool,
    locals: Vec<Binding>,
    values: BTreeMap<Id, Term>,
    span: Option<Span>,
}
impl Checker {
    pub(super) fn hole(&mut self, e: &Expr, expected: Option<&Term>) -> Result<Judgment> {
        let ty = expected.cloned().unwrap_or_else(|| self.meta());
        let mut context = String::new();
        let mut suggestions = vec![];
        for b in &self.locals {
            let t = self.nf(&b.ty);
            if !b.name.is_empty() {
                context += &format!("{} : {t}\n", b.name);
                if t == ty && self.find(&b.name).is_some_and(|v| v.value == b.value) {
                    suggestions.push(b.name.clone())
                }
            }
        }
        if self.prove(&ty, true) {
            suggestions.push("Refl".into())
        } else if self.prove(&ty, false) {
            suggestions.push("evidence".into())
        }
        context += &format!("⊢ {ty}");
        let mut diagnostic = self.error(
            e,
            format!("unresolved expression or proof hole ?\n{context}"),
        );
        diagnostic.goal = Some(context);
        self.report.errors.push(diagnostic);
        if let Some(span) = &e.span {
            self.report.info.push(Info {
                span: span.clone(),
                ty: ty.to_string(),
                definition: None,
                suggestions,
                fields: vec![],
            })
        }
        Ok((c("#hole"), ty))
    }
    pub(super) fn discharge(&mut self, goals: &[Term], e: &Expr) -> Result<()> {
        for goal in goals {
            self.require(goal, false, e)?;
        }
        Ok(())
    }
    pub(super) fn require(&mut self, goal: &Term, refl: bool, e: &Expr) -> Result<()> {
        if self.nf(goal).metas() {
            // A later argument can determine the family parameter of a motive.
            // Retain the *original* local facts, never facts from later branches.
            self.pending.push(Obligation {
                goal: goal.clone(),
                refl,
                locals: self.locals.clone(),
                values: self.let_values.clone(),
                span: e.span.clone(),
            });
        } else if !self.prove(goal, refl) {
            return Err(self.error(e, self.evidence_error(goal)));
        }
        Ok(())
    }
    // Keep the name of a defined predicate while displaying computed arguments.
    fn evidence_error(&self, goal: &Term) -> String {
        let (name, args) = goal.named();
        let shown = if self.defs.contains_key(name) {
            call(name, args.iter().map(|arg| self.nf(arg)))
        } else {
            self.nf(goal)
        };
        format!("cannot establish evidence: {shown}")
    }
    pub(super) fn finish_proofs(&mut self) {
        for o in std::mem::take(&mut self.pending) {
            self.locals = o.locals;
            self.let_values = o.values;
            if !self.prove(&o.goal, o.refl) {
                self.report
                    .errors
                    .push(Diagnostic::new(o.span, self.evidence_error(&o.goal)))
            }
        }
    }
    pub(super) fn prove(&self, goal: &Term, refl: bool) -> bool {
        self.search(goal, refl, 64)
    }
    // Equality hypotheses form undirected edges, not rewrite rules for
    // conversion. Consume each edge at most once, even in a cycle. No solving
    // or cross-carrier steps are allowed during proof search.
    fn equality_chain(&self, ty: &Term, start: &Term, end: &Term, limit: usize) -> bool {
        let mut edges: Vec<_> = self
            .locals
            .iter()
            .rev()
            .filter(|b| b.evidence)
            .filter_map(|b| {
                let fact = self.nf(&b.ty);
                let ("=", [carrier, x, y]) = fact.named() else {
                    return None;
                };
                (!fact.metas() && self.defeq(ty, carrier)).then(|| (x.clone(), y.clone()))
            })
            .take(limit)
            .collect();
        let mut frontier = vec![start.clone()];
        while let Some(here) = frontier.pop() {
            let mut i = 0;
            while i < edges.len() {
                let (x, y) = &edges[i];
                let next = if self.defeq(&here, x) {
                    edges.swap_remove(i).1
                } else if self.defeq(&here, y) {
                    edges.swap_remove(i).0
                } else {
                    i += 1;
                    continue;
                };
                if self.defeq(&next, end) {
                    return true;
                }
                frontier.push(next);
            }
        }
        false
    }
    fn search(&self, goal: &Term, refl: bool, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        let subgoal = |t: Term| self.search(&t, false, depth - 1);
        let goal = self.nf(goal);
        if goal.metas() {
            return false;
        }
        if let ("=", [_, a, b]) = goal.named()
            && self.defeq(a, b)
        {
            return true;
        }
        if refl {
            return false;
        }
        for binding in self.locals.iter().filter(|b| b.evidence) {
            let fact = self.nf(&binding.ty);
            if self.defeq(&fact, &goal) {
                return true;
            }
            // All p [x, ...] entails p x. Check the whole application, not
            // just the element: both the predicate and its captures matter.
            if let ("All", [_, p, List(xs)]) = fact.named()
                && xs
                    .iter()
                    .any(|x| self.defeq(&p.clone().app(x.clone()), &goal))
            {
                return true;
            }
        }
        match goal.named() {
            ("=", [ty, a, b]) => self.equality_chain(ty, a, b, depth),
            ("<", [Nat(a), Nat(b)]) => a < b,
            ("<=", [Nat(a), Nat(b)]) => a <= b,
            (">", [Nat(a), Nat(b)]) => a > b,
            (">=", [Nat(a), Nat(b)]) => a >= b,
            (">=" | "<=", [a, b]) if a == b => true,
            (">=", [_, Nat(n)]) if *n == Default::default() => true,
            (">", [x, Nat(n)]) if *n == Default::default() => {
                let positive = |v: &Term| subgoal(call(">", [v.clone(), Nat(0u8.into())]));
                match x.named() {
                    ("+", [a, b]) => positive(a) || positive(b),
                    ("*", [a, b]) => positive(a) && positive(b),
                    _ => false,
                }
            }
            ("Member", [key, List(keys)]) => keys.contains(key),
            ("All", [_, p, List(xs)]) => xs.iter().all(|x| subgoal(p.clone().app(x.clone()))),
            ("Missing", [Row(fs), Text(k)]) => !fs.contains_key(k),
            ("HasField", [row, Text(k), t]) => {
                self.field_type(row, k).is_some_and(|a| self.defeq(&a, t))
            }
            _ => false,
        }
    }
}
