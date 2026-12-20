use super::*;
use proof::Proof;

pub(super) struct Obligation {
    id: Id,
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
    pub(super) fn discharge(&mut self, goals: &[(Id, Term)], e: &Expr) -> Result<()> {
        for (id, goal) in goals {
            self.resolve(*id, goal, false, e)?;
        }
        Ok(())
    }
    pub(super) fn require(&mut self, goal: &Term, refl: bool, e: &Expr) -> Result<Id> {
        let id = self.id();
        self.resolve(id, goal, refl, e)?;
        Ok(id)
    }
    fn resolve(&mut self, id: Id, goal: &Term, refl: bool, e: &Expr) -> Result<()> {
        if self.nf(goal).metas() {
            // A later argument can determine the family parameter of a motive.
            // Retain the *original* local facts, never facts from later branches.
            self.pending.push(Obligation {
                id,
                goal: goal.clone(),
                refl,
                locals: self.locals.clone(),
                values: self.let_values.clone(),
                span: e.span.clone(),
            });
        } else {
            let proof = self
                .derive(goal, refl)
                .ok_or_else(|| self.error(e, self.evidence_error(goal)))?;
            self.certificates.insert(id, proof);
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
            if let Some(proof) = self.derive(&o.goal, o.refl) {
                self.certificates.insert(o.id, proof);
            } else {
                self.report
                    .errors
                    .push(Diagnostic::new(o.span, self.evidence_error(&o.goal)))
            }
        }
    }
    fn prove(&self, goal: &Term, refl: bool) -> bool {
        self.derive(goal, refl).is_some()
    }
    fn derive(&self, goal: &Term, refl: bool) -> Option<Proof> {
        self.search(goal, refl, 64)
    }
    // Diagnostics only. Identify a failing key without copying the policy
    // into the reporter or exposing the prelude's private names.
    pub(super) fn failed_element(&self, goal: &Term) -> Option<String> {
        let goal = self.nf(goal);
        let ("All", [_, p, List(xs)]) = goal.named() else {
            return None;
        };
        xs.iter().find_map(|x| match x {
            Text(key) if !self.prove(&p.clone().app(x.clone()), false) => Some(key.clone()),
            _ => None,
        })
    }
    // Only search treats equality hypotheses as undirected edges. Submit a
    // directed proof, not a claim that the endpoints are convertible.
    fn equality_chain(&self, ty: &Term, start: &Term, end: &Term, limit: usize) -> Option<Proof> {
        use proof::Equality::*;
        let mut edges: Vec<_> = self
            .locals
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, b)| b.evidence)
            .filter_map(|(slot, b)| {
                let fact = self.nf(&b.ty);
                let ("=", [carrier, x, y]) = fact.named() else {
                    return None;
                };
                (!fact.metas() && self.defeq(ty, carrier)).then(|| (slot, x.clone(), y.clone()))
            })
            .take(limit)
            .collect();
        let mut frontier = vec![(start.clone(), None::<proof::Equality>)];
        while let Some((here, path)) = frontier.pop() {
            let mut i = 0;
            while i < edges.len() {
                let (slot, x, y) = &edges[i];
                let slot = *slot;
                let (next, step) = if self.defeq(&here, x) {
                    (edges.swap_remove(i).2, Hyp(slot))
                } else if self.defeq(&here, y) {
                    (edges.swap_remove(i).1, Sym(Box::new(Hyp(slot))))
                } else {
                    i += 1;
                    continue;
                };
                let extended = match &path {
                    Some(prefix) => Trans(Box::new(prefix.clone()), Box::new(step)),
                    None => step,
                };
                if self.defeq(&next, end) {
                    return Some(Proof::Equality(extended));
                }
                frontier.push((next, Some(extended)));
            }
        }
        None
    }
    fn search(&self, goal: &Term, refl: bool, depth: usize) -> Option<Proof> {
        if depth == 0 {
            return None;
        }
        let subgoal = |t: Term| self.search(&t, false, depth - 1);
        let goal = self.nf(goal);
        if goal.metas() {
            return None;
        }
        if let ("=", [_, a, b]) = goal.named()
            && self.defeq(a, b)
        {
            return Some(Proof::Refl);
        }
        if refl {
            return None;
        }
        if proof::computes(self, &goal) {
            return Some(Proof::Compute);
        }
        // A comparison proposes a witness for a checked order lemma. None
        // of these BigUint decisions is used by replay to establish a goal.
        match goal.named() {
            (">", [Nat(a), Nat(b)]) | ("<", [Nat(b), Nat(a)]) if a > b => {
                return Some(Proof::Strict(a - b - 1u8));
            }
            (">=", [Nat(a), Nat(b)]) | ("<=", [Nat(b), Nat(a)]) if a >= b => {
                return Some(Proof::NonStrict);
            }
            (">=" | "<=", [a, b]) if a == b => return Some(Proof::NonStrict),
            (">=", [_, Nat(n)]) if *n == Default::default() => return Some(Proof::NonStrict),
            _ => (),
        }
        if let ("Member", [key, List(keys)]) = goal.named()
            && let Some(i) = keys.iter().position(|k| k == key)
        {
            return Some(Proof::Member(i));
        }
        for (local, binding) in self.locals.iter().enumerate().filter(|(_, b)| b.evidence) {
            let fact = self.nf(&binding.ty);
            if self.defeq(&fact, &goal) {
                return Some(Proof::Local(local));
            }
            if let ("All", [_, p, List(xs)]) = fact.named()
                && let Some(index) = xs
                    .iter()
                    .position(|x| self.defeq(&p.clone().app(x.clone()), &goal))
            {
                return Some(Proof::Element { local, index });
            }
        }
        match goal.named() {
            ("=", [ty, a, b]) => self.equality_chain(ty, a, b, depth),
            (">", [x, Nat(n)]) if *n == Default::default() => {
                let positive =
                    |v: &Term| subgoal(call(">", [v.clone(), Nat(0u8.into())])).map(Box::new);
                match x.named() {
                    ("+", [a, b]) => positive(a)
                        .map(Proof::AddLeft)
                        .or_else(|| positive(b).map(Proof::AddRight)),
                    ("*", [a, b]) => Some(Proof::Product(positive(a)?, positive(b)?)),
                    _ => None,
                }
            }
            ("All", [_, p, List(xs)]) => xs
                .iter()
                .map(|x| subgoal(p.clone().app(x.clone())))
                .collect::<Option<_>>()
                .map(Proof::All),
            ("HasField", [row, Text(k), t]) => {
                let ("extend", [Text(key), _, rest]) = row.named() else {
                    return None;
                };
                if key == k {
                    return None;
                }
                let tail = call("HasField", [rest.clone(), Text(k.clone()), t.clone()]);
                Some(Proof::Tail(Box::new(subgoal(tail)?)))
            }
            _ => None,
        }
    }
}
