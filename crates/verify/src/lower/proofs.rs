//! Untrusted expansion, while the original local telescope is still in
//! scope. Match lowering moves binders, so a positional certificate cannot
//! be copied into an eliminator. Propose ordinary terms instead. The probe
//! and replay both check them; neither imports this expansion table.
use super::*;
use proof::{Edge, Proof};

// Each level must normalize inside the ordinary conversion budget. The
// total proof budget and the depth of nested suffix bindings are separate.
const CHUNK: usize = 16;
const GROUP: usize = CHUNK * CHUNK;

impl Checker {
    // A dependent type can contain applications with evidence arguments,
    // just like a definition. Include the separately synthesized entry.
    pub(crate) fn expand_item(&mut self, item: &ItemKind) -> Result<()> {
        match item {
            ItemKind::Signature(n, expr) => {
                let ty = self.signatures.remove(n).unwrap();
                let ty = self.expanded_proofs(&ty, false).unwrap_or(ty);
                let signature = self.lower_type(ty);
                self.require_lowered(n, expr, &signature)?;
                self.signatures.insert(n.clone(), signature);
            }
            ItemKind::Def(n, expr) => {
                if let Some(body) = self.expanded_proofs(Bodies::new(self).require(n), false) {
                    self.define(n.clone(), body);
                }
                if let Some(ty) = self.expanded_proofs(&self.globals[n].ty, false) {
                    self.globals.get_mut(n).unwrap().ty = ty;
                }
                self.require_lowered(n, expr, Bodies::new(self).require(n))?;
                self.require_lowered(n, expr, &self.globals[n].ty)?;
                if n == "main"
                    && let Some(entry) = self.entry.take()
                {
                    let entry = self.expanded_proofs(&entry, false).unwrap_or(entry);
                    self.require_lowered(n, expr, &entry)?;
                    self.entry = Some(entry);
                }
            }
            // Constructors must expand before deriving handler types.
            ItemKind::Data(..) => {}
        }
        Ok(())
    }

    pub(crate) fn propose_proof(
        &mut self,
        id: Id,
        proof: &Proof,
        goal: &Term,
        span: Option<Span>,
    ) -> Result<()> {
        let Some(mut term) = self.proof_term(proof, goal, &mut 65_536) else {
            return Err(Diagnostic::new(
                span,
                "could not expand evidence into a bounded proof term",
            ));
        };
        if term != c("#proof")
            && !self
                .globals
                .get(term.named().0)
                .is_some_and(|b| b.role == Role::Theorem)
        {
            term = call("#evidence.retain", [self.zonk(goal), term]);
        }
        self.proof_terms.insert(id, term);
        Ok(())
    }

    // A normalized fold can leave `(x => y => ...) a b` under its
    // handler lambdas. A bare inner lambda has no synthesizable type.
    // Contract only local arguments: no duplication of computations.
    fn open_callbacks(&self, t: &Term) -> Term {
        if let App(f, args) = t
            && matches!(**f, Lam(..))
        {
            let mut head = (**f).clone();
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
            Proof::Equality(path) => self.equation_term(path, budget),
            Proof::Apply(rule, premises) => {
                let goal = self.simplify(goal);
                let mut term = call(
                    &rule.name,
                    rule.values(&goal)?.iter().map(|x| self.open_callbacks(x)),
                );
                for (p, ty) in premises.iter().zip(rule.premises(self, &goal)?) {
                    term = term.app(self.proof_term(p, &ty, budget)?);
                }
                Some(term)
            }
            Proof::Member(_) | Proof::Element { .. } | Proof::All(_) => {
                let source = match proof {
                    Proof::Element { local, .. } => &self.locals.get(*local)?.ty,
                    _ => goal,
                };
                // Preserve the original typed predicate: unfolding can erase
                // arguments of a division under Requires, for example.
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
                match proof {
                    Proof::All(ps) => {
                        let [a, p] = params else { return None };
                        self.all_term(a, p, xs, ps, budget)
                    }
                    Proof::Member(i) => {
                        let mut h = call(
                            "#list.here",
                            [xs.get(*i)?.clone(), List(xs[i + 1..].to_vec())],
                        );
                        let groups = Groups::new(self, c("Text"), xs, *i, budget)?;
                        for (tail, blocks) in &groups.parts {
                            h = call("#list.weakenBlocks", params.iter().cloned())
                                .app(tail.clone())
                                .app(blocks.clone())
                                .app(h);
                        }
                        Some(groups.close(h))
                    }
                    Proof::Element { local, index } => {
                        let x = xs.get(*index)?;
                        let mut h = self.locals.get(*local)?.value.clone();
                        let groups =
                            Groups::new(self, params.first()?.clone(), xs, *index, budget)?;
                        for (tail, blocks) in groups.parts.iter().rev() {
                            h = call("#list.suffixBlocks", params.iter().cloned())
                                .app(tail.clone())
                                .app(blocks.clone())
                                .app(h);
                        }
                        Some(
                            groups.close(
                                call("#list.head", params.iter().cloned())
                                    .app(x.clone())
                                    .app(List(xs[index + 1..].to_vec()))
                                    .app(h),
                            ),
                        )
                    }
                    _ => None,
                }
            }
        }
    }

    // Apply the same introduction lemmas at both levels, first to the
    // elements of each block, then to the proofs about the blocks.
    fn all_block(
        params: &[Term; 2],
        xs: &[Term],
        budget: &mut usize,
        prove: impl Fn(usize, &mut usize) -> Option<Term>,
    ) -> Option<Term> {
        let mut h = call("#list.empty", params.clone());
        for (i, x) in xs.iter().enumerate().rev() {
            *budget = budget.checked_sub(xs.len() - i)?;
            h = call("#list.prepend", params.clone())
                .app(x.clone())
                .app(List(xs[i + 1..].to_vec()))
                .app(prove(i, budget)?)
                .app(h);
        }
        Some(h)
    }

    fn all_term(
        &self,
        a: &Term,
        p: &Term,
        xs: &[Term],
        proofs: &[Proof],
        budget: &mut usize,
    ) -> Option<Term> {
        if xs.len() != proofs.len() {
            return None;
        }
        let params = [a.clone(), p.clone()];
        let block = |start: usize, budget: &mut usize| {
            let chunk = &xs[start..(start + CHUNK).min(xs.len())];
            Self::all_block(&params, chunk, budget, |i, budget| {
                self.proof_term(&proofs[start + i], &p.clone().app(chunk[i].clone()), budget)
            })
        };
        if xs.len() <= CHUNK {
            return block(0, budget);
        }
        let outer = [c("List").app(a.clone()), call("All", params.clone())];
        let mut h = call("#list.empty", params.clone());
        let groups = Groups::new(self, a.clone(), xs, xs.len(), budget)?;
        for (index, (tail, bs)) in groups.parts.iter().enumerate() {
            let start = (groups.parts.len() - 1 - index) * GROUP;
            let List(blocks) = bs else { return None };
            let left = Self::all_block(&outer, blocks, budget, |i, budget| {
                block(start + i * CHUNK, budget)
            })?;
            h = call("#list.joinBlocks", params.clone())
                .app(tail.clone())
                .app(bs.clone())
                .app(left)
                .app(h);
        }
        Some(groups.close(h))
    }

    // Use the ordinary sealed theorems whenever the carrier visibly has
    // sort Type. Otherwise specialize their checked bodies directly. Replay
    // checks every resulting substitution at its actual carrier and sort.
    fn equation_term(&self, path: &[Edge], budget: &mut usize) -> Option<Term> {
        *budget = budget.checked_sub(path.len())?;
        let mut result: Option<(Term, Term)> = None;
        for edge in path {
            let b = self.locals.get(edge.slot)?;
            let eq = self.expose_alias(&self.zonk(&b.ty));
            let ("=", [a, x, y]) = eq.named() else {
                return None;
            };
            let small = match a {
                Local(..) => self
                    .locals
                    .iter()
                    .any(|v| &v.value == a && v.ty == c("Type")),
                _ => self
                    .globals
                    .get(a.named().0)
                    .is_some_and(|v| inductive::peel(v.ty.clone()).1 == c("Type")),
            };
            let step = |name: &str, args: Vec<Term>| {
                if small {
                    return Some(call(name, args));
                }
                let lemma = self.hints.equality_bodies.get(name)?;
                let body = args.into_iter().fold(lemma.clone(), Term::app);
                Some(self.expose_alias(&body))
            };
            let (from, to, h) = if edge.reverse {
                (
                    y,
                    x,
                    step(
                        "sym",
                        vec![a.clone(), x.clone(), y.clone(), b.value.clone()],
                    )?,
                )
            } else {
                (x, y, b.value.clone())
            };
            result = Some(match result {
                None => (from.clone(), h),
                Some((start, p)) => (
                    start.clone(),
                    step(
                        "trans",
                        vec![a.clone(), start, from.clone(), to.clone(), p, h],
                    )?,
                ),
            });
        }
        result.map(|(_, p)| p)
    }

    // Only an erased induction can use arbitrary local proof terms.
    // Elsewhere require a sealed head: evaluation stops before evaluating
    // its arguments, just as it would for the original certificate.
    pub(crate) fn expanded_proofs(&self, value: &Term, induction: bool) -> Option<Term> {
        let terms = &self.proof_terms;
        if terms.is_empty() {
            return None;
        }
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

// Tail first. Each suffix is a local bound to the checked concatenation of
// the preceding local and one group. The expanded tree contains a constant
// number of copies of each block, not one suffix per group. No slice rule.
struct Groups {
    parts: Vec<(Term, Term)>,
    bindings: Vec<(Id, Term)>,
}
impl Groups {
    fn new(
        env: &Checker,
        element: Term,
        xs: &[Term],
        end: usize,
        budget: &mut usize,
    ) -> Option<Self> {
        // Bound nested let depth as well as the total amount of syntax.
        if end.div_ceil(GROUP) > 32 {
            return None;
        }
        *budget = budget.checked_sub(xs.len())?;
        let mut tail = List(xs[end..].to_vec());
        let mut parts = vec![];
        let mut bindings = vec![];
        for start in (0..end).step_by(GROUP).rev() {
            let bs = List(
                xs[start..end.min(start + GROUP)]
                    .chunks(CHUNK)
                    .map(|chunk| List(chunk.to_vec()))
                    .collect(),
            );
            parts.push((tail.clone(), bs.clone()));
            if start != 0 {
                let id = env.id();
                bindings.push((id, call("#list.blocks", [element.clone(), tail, bs])));
                tail = Local(id, String::new());
            }
        }
        Some(Self { parts, bindings })
    }
    fn close(self, body: Term) -> Term {
        self.bindings.into_iter().rev().fold(body, |body, (id, v)| {
            Lam(id, String::new(), Box::new(body)).app(v)
        })
    }
}
