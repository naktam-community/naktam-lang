use super::*;
use proof::{Edge, Proof};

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
            let t = self.simplify(&b.ty);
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
                resolution: false,
                definition: None,
                display: self.displays.share(InfoDisplay {
                    ty: ty.to_string(),
                    suggestions,
                    fields: vec![],
                }),
            })
        }
        Ok((c("#hole"), ty))
    }
    pub(super) fn is_evidence(&self, e: &Expr) -> bool {
        matches!(&e.kind, E::Var(n) if n == "evidence" && self.find(n).is_none())
    }
    // Inserting an omitted ?{T} and checking `evidence` against T are the
    // same request. The checked goal determines how to solve it.
    pub(super) fn evidence_argument(
        &mut self,
        goal: &Term,
        call: &mut infer::Arguments<'_>,
    ) -> Term {
        if let Some(key) = self.interface_key(goal) {
            let indexed = self.dictionaries.inductives.contains_key(key.named().0);
            let slot = self.dictionary_slot(key, call.span.clone(), call.origin);
            if indexed && let Meta(id) = slot {
                call.indexed.push(id);
            }
            return slot;
        }
        let id = self.id();
        call.proofs.push((id, goal.clone()));
        Certificate(id)
    }
    pub(super) fn discharge(&mut self, goals: &infer::Arguments<'_>, e: &Expr) -> Result<()> {
        for (id, goal) in &goals.proofs {
            self.resolve(*id, goal, false, e)?;
        }
        Ok(())
    }
    pub(super) fn require_refl(&mut self, goal: &Term, e: &Expr) -> Result<Id> {
        let id = self.id();
        self.resolve(id, goal, true, e)?;
        Ok(id)
    }
    fn resolve(&mut self, id: Id, goal: &Term, refl: bool, e: &Expr) -> Result<()> {
        if self.simplify(goal).metas() {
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
            self.propose_proof(id, &proof, goal, e.span.clone())?;
        }
        Ok(())
    }
    // Keep the name of a defined predicate while displaying computed arguments.
    fn evidence_error(&self, goal: &Term) -> String {
        let (name, args) = goal.named();
        let shown = if Bodies::new(self).contains(name) {
            call(name, args.iter().map(|arg| self.simplify(arg)))
        } else {
            self.simplify(goal)
        };
        // A large computed constructor can be stuck behind its evidence when
        // the first display pass spends the shared budget. On a *failed*
        // equality show two distinct forms of the same constructor if one
        // further display step exposes them. This never retries proof search.
        if let ("=", [_, left, right]) = shown.named() {
            for (stuck, value, flipped) in [(left, right, false), (right, left, true)] {
                let head = value.named().0;
                if self.constructor_slots(head).is_some()
                    && stuck.named().0 != head
                    && let reduced = self.nf(stuck)
                    && reduced.named().0 == head
                    && reduced != *value
                {
                    let (a, b) = if flipped {
                        (value, &reduced)
                    } else {
                        (&reduced, value)
                    };
                    return format!("cannot establish evidence: {a} = {b}");
                }
            }
        }
        format!("cannot establish evidence: {shown}")
    }
    pub(super) fn finish_proofs(&mut self) {
        for o in std::mem::take(&mut self.pending) {
            self.locals = o.locals;
            self.restore_lets(o.values);
            if let Some(proof) = self.derive(&o.goal, o.refl) {
                if let Err(d) = self.propose_proof(o.id, &proof, &o.goal, o.span) {
                    self.report.errors.push(d);
                }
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
        let goal = self.simplify(goal);
        let ("All", [_, p, List(xs)]) = goal.named() else {
            return None;
        };
        xs.iter().find_map(|x| match x {
            Text(key) if !self.prove(&p.clone().app(x.clone()), false) => Some(key.clone()),
            _ => None,
        })
    }
    pub(super) fn lemmas(&mut self) -> anyhow::Result<()> {
        let mut file = naktam_syntax::parse(include_str!("lemmas.nk"))?;
        let names = BTreeMap::from([("retainProof".into(), "#evidence.retain".into())]);
        naktam_elab::resolve::Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        let checked = self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        // The small signatures cannot be instantiated at proofs or Type.
        // Keep the checked bodies as inlining templates for those cases.
        for name in ["sym", "trans"] {
            self.hints
                .equality_bodies
                .insert(name.into(), checked[name].clone());
        }
        Ok(())
    }

    // Only search treats equality hypotheses as undirected edges. Submit a
    // directed proof, not a claim that the endpoints are convertible.
    fn equality_chain(&self, ty: &Term, start: &Term, end: &Term, limit: usize) -> Option<Proof> {
        let mut edges: Vec<_> = self
            .locals
            .iter()
            .enumerate()
            .rev()
            .filter(|(_, b)| b.role == Role::Hypothesis)
            .filter_map(|(slot, b)| {
                let fact = self.simplify(&b.ty);
                let ("=", [carrier, x, y]) = fact.named() else {
                    return None;
                };
                (!fact.metas() && self.compatible(ty, carrier))
                    .then(|| (slot, x.clone(), y.clone()))
            })
            .take(limit)
            .collect();
        let mut frontier = vec![(start.clone(), Vec::new())];
        while let Some((here, path)) = frontier.pop() {
            let mut i = 0;
            while i < edges.len() {
                let (slot, x, y) = &edges[i];
                let slot = *slot;
                let (next, reverse) = if self.compatible(&here, x) {
                    (edges.swap_remove(i).2, false)
                } else if self.compatible(&here, y) {
                    (edges.swap_remove(i).1, true)
                } else {
                    i += 1;
                    continue;
                };
                let mut extended = path.clone();
                extended.push(Edge { slot, reverse });
                if self.compatible(&next, end) {
                    return Some(Proof::Equality(extended));
                }
                frontier.push((next, extended));
            }
        }
        None
    }
    // Index sealed proofs whose leading parameters appear in order as
    // P x y or inside an operand, e.g. P (f x y) z. This is only a hint
    // for search: replay never reads this table or matches a theorem.
    pub(super) fn index_introduction(&mut self, name: &str, ty: &Term) {
        let (params, result) = inductive::peel(ty.clone());
        let (head, args) = result.named();
        if !self.globals.contains_key(head) {
            return;
        }
        // A checked conclusion can fix trailing operands to literals.
        // E.g. a successor normalizes to (+ n 1); only n is a parameter.
        let parameters = |xs: &[Term]| {
            let count = xs
                .iter()
                .zip(&params)
                .take_while(|(x, (_, i, ..))| matches!(x, Local(j, _) if i == j))
                .count();
            (count > 0 && xs[count..].iter().all(|x| matches!(x, Nat(_) | Text(_))))
                .then_some(count)
        };
        let (operand, arity) = if let Some(n) = parameters(args) {
            (None, n)
        } else if let Some(pair) = args
            .iter()
            .enumerate()
            .find_map(|(i, x)| parameters(self.nf(x).named().1).map(|n| (Some(i), n)))
        {
            pair
        } else {
            return;
        };
        let rules = self.hints.introductions.entry(head.into()).or_default();
        let rule = proof::Rule {
            name: name.into(),
            operand,
            arity,
        };
        // Try a direct witness before recursively searching for premises.
        if arity == params.len() {
            rules.insert(0, rule);
        } else {
            rules.push(rule);
        }
    }

    fn introduce(&self, goal: &Term, depth: usize) -> Option<Proof> {
        self.hints
            .introductions
            .get(goal.named().0)?
            .iter()
            .find_map(|rule| {
                let premises = rule
                    .premises(self, goal)?
                    .iter()
                    .map(|p| self.search(p, false, depth - 1))
                    .collect::<Option<_>>()?;
                Some(Proof::Apply(rule.clone(), premises))
            })
    }

    fn search(&self, goal: &Term, refl: bool, depth: usize) -> Option<Proof> {
        if depth == 0 {
            return None;
        }
        let subgoal = |t: Term| self.search(&t, false, depth - 1);
        let goal = self.simplify(goal);
        if goal.metas() {
            return None;
        }
        if let ("=", [_, a, b]) = goal.named()
            && self.compatible(a, b)
        {
            return Some(Proof::Refl);
        }
        if refl {
            return None;
        }
        if let ("Member", [key, List(keys)]) = goal.named()
            && let Some(i) = keys.iter().position(|k| k == key)
        {
            return Some(Proof::Member(i));
        }
        for (local, binding) in self
            .locals
            .iter()
            .enumerate()
            .filter(|(_, b)| b.role == Role::Hypothesis)
        {
            let fact = self.simplify(&binding.ty);
            if self.compatible(&fact, &goal) {
                return Some(Proof::Local(local));
            }
            if let ("All", [_, p, List(xs)]) = fact.named()
                && let Some(index) = xs
                    .iter()
                    .position(|x| self.compatible(&p.clone().app(x.clone()), &goal))
            {
                return Some(Proof::Element { local, index });
            }
        }
        match goal.named() {
            ("=", [ty, a, b]) => self.equality_chain(ty, a, b, depth),
            ("All", [_, p, List(xs)]) => xs
                .iter()
                .map(|x| subgoal(p.clone().app(x.clone())))
                .collect::<Option<_>>()
                .map(Proof::All),
            _ => self.introduce(&goal, depth),
        }
    }
}
