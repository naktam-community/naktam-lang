//! Untrusted expansion, while the original local telescope is still in
//! scope. Match lowering moves binders, so a positional certificate cannot
//! be copied into an eliminator. Propose ordinary terms instead. The probe
//! and replay both check them; neither imports this expansion table.
use super::*;
use proof::{Input, Proof, Run, Side};

const CHUNK: usize = 16;

impl Checker {
    // A dependent type can contain applications with evidence arguments,
    // just like a definition. Include the separately synthesized entry.
    pub(crate) fn expand_item(&mut self, item: &ItemKind) {
        match item {
            ItemKind::Signature(n, _) => {
                let ty = self.signatures.remove(n).unwrap();
                let ty = self.expanded_proofs(&ty, false).unwrap_or(ty);
                self.signatures.insert(n.clone(), self.lower_type(ty));
            }
            ItemKind::Def(n, _) => {
                if let Some(body) = self.expanded_proofs(&self.defs[n], false) {
                    self.defs.insert(n.clone(), body);
                }
                if let Some(ty) = self.expanded_proofs(&self.globals[n].ty, false) {
                    self.globals.get_mut(n).unwrap().ty = ty;
                }
                if n == "main"
                    && let Some(entry) = &self.entry
                    && let Some(entry) = self.expanded_proofs(entry, false)
                {
                    self.entry = Some(entry);
                }
            }
            // Constructors must expand before deriving handler types.
            ItemKind::Data(..) => {}
        }
    }

    pub(crate) fn propose_proof(&mut self, id: Id, proof: &Proof, goal: &Term) {
        if self.proof_terms.is_none() || matches!(proof, Proof::Refl) && !self.expand_evidence {
            return;
        }
        let Some(mut term) = self.proof_term(proof, goal, &mut 65_536) else {
            return;
        };
        if self.expand_evidence && (matches!(term, Local(..)) || term.named().0 == "#subst") {
            term = call("#evidence.retain", [self.zonk(goal), term]);
        }
        if let Some(terms) = &mut self.proof_terms {
            terms.insert(id, term);
        }
    }

    // A normalized fold can leave `(x => y => ...) a b` under its
    // handler lambdas. A bare inner lambda has no synthesizable type.
    // Contract only local arguments: no duplication of computations.
    fn open_callbacks(&self, t: &Term) -> Term {
        if let App(f, args) = t
            && matches!(**f, Lam(..))
        {
            let mut head = *f.clone();
            for (j, arg) in args.iter().enumerate() {
                match (&head, arg) {
                    (Lam(i, _, body), Local(..)) => head = self.subst(body, *i, arg),
                    _ => {
                        return args[j..]
                            .iter()
                            .map(|x| self.open_callbacks(x))
                            .fold(head, Term::app);
                    }
                }
            }
            return self.open_callbacks(&head);
        }
        t.map_children(|x| self.open_callbacks(x))
    }

    fn proof_term(&self, proof: &Proof, goal: &Term, budget: &mut usize) -> Option<Term> {
        *budget = budget.checked_sub(1)?;
        match proof {
            Proof::Refl => Some(
                self.law_witness(&self.nf(goal))
                    .unwrap_or_else(|| c("#proof")),
            ),
            Proof::Local(slot) => Some(self.locals.get(*slot)?.value.clone()),
            Proof::Subst(..) => Some(self.equation_term(proof, budget)?.0),
            Proof::Apply(rule, premises) => {
                let goal = self.simplify(goal);
                if let (">", [x, Nat(zero)]) = goal.named()
                    && *zero == Default::default()
                    && let Some(n) = self.successor(x)
                {
                    return Some(c("#order.successorPositive").app(n.clone()));
                }
                let source = match rule.operand {
                    None => &goal,
                    Some(i) => goal.named().1.get(i)?,
                };
                let mut term = call(
                    &rule.name,
                    source.named().1.iter().map(|x| self.open_callbacks(x)),
                );
                for (p, ty) in premises.iter().zip(rule.premises(self, &goal)?) {
                    term = term.app(self.proof_term(p, &ty, budget)?);
                }
                Some(term)
            }
            Proof::Chain(local, runs) => {
                let (source, mut fact) = match local {
                    Some(i) => {
                        let b = self.locals.get(*i)?;
                        (&b.ty, Some(b.value.clone()))
                    }
                    None => (goal, None),
                };
                // Only the list must compute. Preserve the original typed
                // predicate: unfolding it can erase proof arguments, e.g.
                // a division under Requires in a dependent map index.
                let exposed = self.expose_alias(&self.zonk(source));
                let source = self.simplify(source);
                let (List(xs), params) = source.named().1.split_last()? else {
                    return None;
                };
                let params = match exposed.named() {
                    (head, [prefix @ .., _])
                        if head == source.named().0 && prefix.len() == params.len() =>
                    {
                        prefix
                    }
                    _ => params,
                };
                *budget = budget.checked_sub(xs.len())?;
                for run in runs {
                    let len = run.positions.len();
                    *budget = budget.checked_sub(len)?;
                    if len > CHUNK {
                        fact = Some(self.grouped_run(run, xs, params, fact?, budget)?);
                        continue;
                    }
                    for step in 0..len {
                        let j = if local.is_some() {
                            step
                        } else {
                            len - 1 - step
                        };
                        let i = run.positions.start + j;
                        let mut term = c(run.name);
                        for input in run.inputs {
                            term = term.app(match input {
                                Input::Param(k) => params.get(*k)?.clone(),
                                Input::Head => xs.get(i)?.clone(),
                                Input::Tail => {
                                    let tail = xs.get(i + 1..)?;
                                    *budget = budget.checked_sub(tail.len())?;
                                    List(tail.to_vec())
                                }
                            });
                        }
                        if let Some(p) = run.proofs.get(j) {
                            let mut ty = self.globals.get(run.name)?.ty.clone();
                            for x in term.named().1 {
                                let Pi(_, id, _, _, rest) = ty else {
                                    return None;
                                };
                                ty = self.subst(&rest, id, x);
                            }
                            let Pi(_, _, _, premise, _) = ty else {
                                return None;
                            };
                            term = term.app(self.proof_term(p, &premise, budget)?);
                        }
                        if let Some(prev) = fact.take() {
                            term = term.app(prev);
                        }
                        fact = Some(term);
                    }
                }
                fact
            }
        }
    }

    // Group adjacent steps into short, transparent prefixes. Projection
    // consumes them forwards; construction starts from the last suffix.
    fn grouped_run(
        &self,
        run: &Run,
        xs: &[Term],
        params: &[Term],
        mut fact: Term,
        budget: &mut usize,
    ) -> Option<Term> {
        let (lemma, forwards) = match run.name {
            "#list.there" => ("#list.weaken", false),
            "#list.tail" => ("#list.suffix", true),
            "#list.prepend" => ("#list.join", false),
            _ => return None,
        };
        let count = run.positions.len().div_ceil(CHUNK);
        if count > 32 {
            return None;
        }
        for step in 0..count {
            let j = if forwards { step } else { count - 1 - step };
            let start = run.positions.start + j * CHUNK;
            let end = (start + CHUNK).min(run.positions.end);
            let chunk = List(xs.get(start..end)?.to_vec());
            let tail = xs.get(end..)?;
            *budget = budget.checked_sub(tail.len())?;
            let mut term = call(lemma, params.iter().cloned())
                .app(List(tail.to_vec()))
                .app(chunk.clone());
            if run.name == "#list.prepend" {
                let proofs = run.proofs.get(j * CHUNK..end - run.positions.start)?;
                let block = evidence::all(proofs.to_vec());
                let ty = call("All", params.iter().cloned()).app(chunk);
                term = term.app(self.proof_term(&block, &ty, budget)?);
            }
            fact = term.app(fact);
        }
        Some(fact)
    }

    // Specialize substitution directly at the equation's actual carrier.
    // The small {a : Type} of sym/trans cannot range over proofs or kinds.
    fn equation_term(&self, proof: &Proof, budget: &mut usize) -> Option<(Term, Term)> {
        *budget = budget.checked_sub(1)?;
        match proof {
            Proof::Local(slot) => {
                let b = self.locals.get(*slot)?;
                Some((b.value.clone(), self.expose_alias(&self.zonk(&b.ty))))
            }
            Proof::Subst(side, witness, payload) => {
                let (h, eq) = self.equation_term(witness, budget)?;
                let ("=", [a, y, z]) = eq.named() else {
                    return None;
                };
                let i = self.id();
                let var = Local(i, String::new());
                let (family, p) = match side {
                    Side::Left if matches!(**payload, Proof::Refl) => {
                        (call("=", [a.clone(), var, y.clone()]), c("#proof"))
                    }
                    Side::Right => {
                        let (p, left) = self.equation_term(payload, budget)?;
                        let ("=", [_, x, _]) = left.named() else {
                            return None;
                        };
                        (call("=", [a.clone(), x.clone(), var]), p)
                    }
                    _ => return None,
                };
                let result = self.subst(&family, i, z);
                let motive = Lam(i, String::new(), Box::new(family));
                Some((
                    call(
                        "#subst",
                        [a.clone(), y.clone(), z.clone(), c("Prop"), motive, h, p],
                    ),
                    result,
                ))
            }
            _ => None,
        }
    }

    // Only an erased induction can use arbitrary local proof terms.
    // Elsewhere require a sealed head: evaluation stops before evaluating
    // its arguments, just as it would for the original certificate.
    pub(crate) fn expanded_proofs(&self, value: &Term, induction: bool) -> Option<Term> {
        let terms = self.proof_terms.as_ref().filter(|p| !p.is_empty())?;
        fn expand(env: &Checker, terms: &BTreeMap<Id, Term>, induction: bool, t: &Term) -> Term {
            if let Certificate(i) = t
                && let Some(term) = terms.get(i)
                && (induction
                    || matches!(term, Const(n) if n == "#proof")
                    || env
                        .globals
                        .get(term.named().0)
                        .is_some_and(|b| b.role == Role::Theorem))
            {
                return term.clone();
            }
            t.map_children(|x| expand(env, terms, induction, x))
        }
        Some(expand(self, terms, induction, value))
    }
}
