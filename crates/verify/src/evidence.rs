use super::*;
use proof::{Input::*, Proof, Run, Side};

pub(super) fn member(i: usize) -> Proof {
    Proof::Chain(
        None,
        vec![
            Run {
                name: "#list.here",
                inputs: &[Head, Tail],
                positions: i..i + 1,
                proofs: vec![],
            },
            Run {
                name: "#list.there",
                inputs: &[Param(0), Head, Tail],
                positions: 0..i,
                proofs: vec![],
            },
        ],
    )
}

pub(super) fn all(proofs: Vec<Proof>) -> Proof {
    Proof::Chain(
        None,
        vec![
            Run {
                name: "#list.empty",
                inputs: &[Param(0), Param(1)],
                positions: 0..1,
                proofs: vec![],
            },
            Run {
                name: "#list.prepend",
                inputs: &[Param(0), Param(1), Head, Tail],
                positions: 0..proofs.len(),
                proofs,
            },
        ],
    )
}

pub(super) fn element(local: usize, i: usize) -> Proof {
    let inputs: &'static [_] = &[Param(0), Param(1), Head, Tail];
    Proof::Chain(
        Some(local),
        vec![
            Run {
                name: "#list.tail",
                inputs,
                positions: 0..i,
                proofs: vec![],
            },
            Run {
                name: "#list.head",
                inputs,
                positions: i..i + 1,
                proofs: vec![],
            },
        ],
    )
}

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
            self.propose_proof(id, &proof, goal);
            self.certificates.insert(id, proof);
        }
        Ok(())
    }
    // Keep the name of a defined predicate while displaying computed arguments.
    fn evidence_error(&self, goal: &Term) -> String {
        let (name, args) = goal.named();
        let shown = if self.defs.contains_key(name) {
            call(name, args.iter().map(|arg| self.simplify(arg)))
        } else {
            self.simplify(goal)
        };
        format!("cannot establish evidence: {shown}")
    }
    pub(super) fn finish_proofs(&mut self) {
        for o in std::mem::take(&mut self.pending) {
            self.locals = o.locals;
            self.let_values = o.values;
            if let Some(proof) = self.derive(&o.goal, o.refl) {
                self.propose_proof(o.id, &proof, &o.goal);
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
        // Open the checked proofs on distinct markers so substitution stays
        // neutral. The resulting recipes are proposals, not new typing rules.
        for (name, params) in [
            ("sym", &["#a", "#x", "#y", "#p"][..]),
            ("trans", &["#a", "#x", "#y", "#z", "#p", "#q"][..]),
        ] {
            let step = checked.simplify(&call(name, params.iter().copied().map(c)));
            self.hints.equality_steps.insert(name.into(), step);
        }
        Ok(())
    }

    // Compile a single rewrite in the checked library into a substitution
    // certificate. Marker interpretation and lemma choice are search hints
    // only. The kernel never sees them; it checks the actual subproofs.
    fn rewrite_step(&self, edge: Proof, prefix: Option<Proof>) -> Option<Proof> {
        let (name, start, end, witness, payload) = if prefix.is_some() {
            ("trans", "#y", "#z", "#q", "#p")
        } else {
            ("sym", "#x", "#y", "#p", "#proof")
        };
        let ("#subst", [a, x, y, sort, Lam(i, _, body), h, v]) =
            self.hints.equality_steps.get(name)?.named()
        else {
            return None;
        };
        let ("=", [carrier, lhs, rhs]) = body.named() else {
            return None;
        };
        if a != &c("#a")
            || carrier != a
            || sort != &c("Prop")
            || x != &c(start)
            || y != &c(end)
            || h != &c(witness)
            || v != &c(payload)
        {
            return None;
        }
        let side = match (lhs, rhs) {
            (Local(j, _), t) if i == j && t == &c("#x") => Side::Left,
            (t, Local(j, _)) if i == j && t == &c("#x") => Side::Right,
            _ => return None,
        };
        Some(Proof::Subst(
            side,
            Box::new(edge),
            Box::new(prefix.unwrap_or(Proof::Refl)),
        ))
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
        let mut frontier = vec![(start.clone(), None::<Proof>)];
        while let Some((here, path)) = frontier.pop() {
            let mut i = 0;
            while i < edges.len() {
                let (slot, x, y) = &edges[i];
                let slot = *slot;
                let (next, step) = if self.compatible(&here, x) {
                    (edges.swap_remove(i).2, Proof::Local(slot))
                } else if self.compatible(&here, y) {
                    (
                        edges.swap_remove(i).1,
                        self.rewrite_step(Proof::Local(slot), None)?,
                    )
                } else {
                    i += 1;
                    continue;
                };
                let extended = match &path {
                    Some(prefix) => self.rewrite_step(step, Some(prefix.clone()))?,
                    None => step,
                };
                if self.compatible(&next, end) {
                    return Some(extended);
                }
                frontier.push((next, Some(extended)));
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
        let parameters = |xs: &[Term]| {
            !xs.is_empty()
                && xs.len() <= params.len()
                && xs
                    .iter()
                    .zip(&params)
                    .all(|(x, (_, i, ..))| matches!(x, Local(j, _) if i == j))
        };
        let operand = if parameters(args) {
            None
        } else if let Some(i) = args.iter().position(|x| parameters(x.named().1)) {
            Some(i)
        } else {
            return;
        };
        self.hints
            .introductions
            .entry(head.into())
            .or_default()
            .push(proof::Rule {
                name: name.into(),
                operand,
            });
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
            return Some(member(i));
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
                return Some(element(local, index));
            }
        }
        match goal.named() {
            ("=", [ty, a, b]) => self.equality_chain(ty, a, b, depth),
            ("All", [_, p, List(xs)]) => xs
                .iter()
                .map(|x| subgoal(p.clone().app(x.clone())))
                .collect::<Option<_>>()
                .map(all),
            _ => self.introduce(&goal, depth),
        }
    }
}
