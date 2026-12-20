//! Structural analysis belongs to elaboration. Replay uses only its own
//! checked constructor slots and fresh branch locals, never these paths.
use super::*;

#[derive(Default)]
pub(crate) struct Recursion {
    position: usize,
    pub(super) moving: BTreeSet<usize>,
    pub(super) history: History,
    paths: BTreeMap<Id, Vec<usize>>,
    name: String,
}

impl Recursion {
    pub(super) fn paths_empty(&self) -> bool {
        self.paths.is_empty()
    }

    // Inspect maximal spines, not the bare constant at their heads. Collect
    // only the suffixes actually needed by calls, not all possible paths.
    fn calls(&mut self, t: &Term, prefix: &[Term], smaller: &BTreeMap<Id, Vec<usize>>) -> bool {
        let (head, args) = t.named();
        if head == self.name {
            let Some(Local(i, _)) = args.get(self.position) else {
                return false;
            };
            let Some(path) = smaller.get(i) else {
                return false;
            };
            for (j, x) in prefix.iter().enumerate() {
                if args[j] != *x {
                    self.moving.insert(j);
                }
            }
            self.paths.insert(*i, path.clone());
            if path.len() > 1 {
                for start in 1..=path.len() {
                    self.history.0.insert(path[start..].to_vec());
                }
            }
            return args.iter().all(|x| self.calls(x, prefix, smaller));
        }
        let mut ok = true;
        t.children(|x| ok = ok && self.calls(x, prefix, smaller));
        ok
    }

    // Drop the index arguments: the IH is already at the child's indices.
    pub(super) fn replace(
        &self,
        t: &Term,
        changing: &[(usize, Term)],
        ih: &[Column],
        kind: Elimination,
    ) -> Term {
        let (head, args) = t.named();
        if head == self.name
            && let Some(Local(i, _)) = args.get(self.position)
            && let Some((j, path)) = self.paths.get(i).and_then(|p| p.split_first())
            && let Some(h) = ih.get(*j)
        {
            return changing
                .iter()
                .map(|(k, _)| &args[*k])
                .chain(&args[self.position + 1..])
                .map(|x| self.replace(x, changing, ih, kind))
                .fold(self.history.read(&h.value, path, kind), Term::app);
        }
        t.map_children(|x| self.replace(x, changing, ih, kind))
    }
}

impl Checker {
    pub(crate) fn structural(
        &self,
        name: &str,
        mut source: &Expr,
        mut value: &Term,
    ) -> Result<Recursion> {
        let mut prefix = vec![];
        while let Lam(i, n, next) = value {
            prefix.push(Local(*i, n.clone()));
            value = next;
        }
        let Case(_, arms) = value else {
            return Err(self.error(
                source,
                "recursion requires a matching lambda on the decreasing parameter",
            ));
        };
        let mut calls = Recursion {
            name: name.into(),
            position: prefix.len(),
            ..Recursion::default()
        };
        while let E::Lambda(_, _, next) = &source.kind {
            source = next;
        }
        for (j, (pat, rhs)) in arms.iter().enumerate() {
            let mut smaller = BTreeMap::new();
            let mut body = rhs;
            self.pattern_paths(pat, Some(&mut vec![]), &mut body, &mut smaller)?;
            if !calls.calls(body, &prefix, &smaller) {
                let at = match &source.kind {
                    E::Match(arms) => arms.get(j).map_or(source, |(_, body)| body),
                    _ => source,
                };
                return Err(self.error(at, "recursive call does not decrease structurally"));
            }
        }
        Ok(calls)
    }

    // Selection consumes one lambda per binding, including hidden indices.
    // Only nonempty paths consisting entirely of child edges are smaller.
    fn pattern_paths<'a>(
        &self,
        pat: &Pattern,
        mut path: Option<&mut Vec<usize>>,
        body: &mut &'a Term,
        out: &mut BTreeMap<Id, Vec<usize>>,
    ) -> Result<()> {
        if !pat.constructor {
            if pat.name != "_" {
                let Lam(i, _, next) = *body else {
                    return Err(Diagnostic::new(pat.span.clone(), "missing pattern binder"));
                };
                if let Some(path) = path.filter(|p| !p.is_empty()) {
                    out.insert(*i, path.clone());
                }
                *body = next;
            }
            return Ok(());
        }
        let mut ordinal = 0;
        for (child, slot) in pat.args.iter().zip(&self.constructors[&pat.name]) {
            if *slot == Slot::Child
                && let Some(p) = path.as_deref_mut()
            {
                p.push(ordinal);
                self.pattern_paths(child, Some(p), body, out)?;
                p.pop();
                ordinal += 1;
            } else {
                self.pattern_paths(child, None, body, out)?;
            }
        }
        Ok(())
    }
}

// The IH at a child normally gives only f(child). For a call on a deeper
// descendant we also need f(child.path). Each handler can supply that by
// projecting the shorter suffix from one of its own hypotheses. Ordinals
// count only recursive slots, never parameters or existential fields.
#[derive(Default)]
pub(super) struct History(BTreeSet<Vec<usize>>);

impl History {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn erased(&self, kind: Elimination) -> bool {
        kind == Elimination::Induct && !self.is_empty()
    }

    // A record of proofs still lives in Type. Keep induction in Prop by
    // passing its table to a continuation: ∀ P : Prop, (Table -> P) -> P.
    // No consumer can recover the table as computational data.
    pub(super) fn proposition(env: &Checker, table: Term) -> Term {
        let i = env.id();
        let p = Local(i, String::new());
        Pi(
            Mode::Explicit,
            i,
            String::new(),
            Box::new(c("Prop")),
            Box::new(arrow(arrow(table, p.clone()), p)),
        )
    }

    // Unpack each child only inside the proof of P. The matrix uses the
    // bound records exactly as in computational history, including when a
    // nested split moves their types through another motive.
    pub(super) fn introduce(env: &Checker, table: Term, records: Vec<Term>) -> Term {
        let p = env.var();
        let k = env.var();
        let proofs: Vec<_> = records.iter().map(|_| env.var()).collect();
        let mut body = k.clone().app(table);
        for (proof, record) in proofs.iter().zip(records).rev() {
            let continuation = lambdas([record].into_iter(), body);
            body = proof.clone().app(p.clone()).app(continuation);
        }
        lambdas(proofs.into_iter().chain([p, k]), body)
    }

    fn label(path: &[usize]) -> String {
        format!("#result{path:?}")
    }

    pub(super) fn result(
        &self,
        env: &Checker,
        root: &Column,
        ty: &Term,
        plan: &mut Plan,
    ) -> Option<Term> {
        if self.is_empty() {
            return Some(ty.clone());
        }
        let Local(id, _) = root.value else {
            return None;
        };
        let (family, args) = root.ty.named();
        let rec = Elimination::Rec.name(family);
        let layout = env.recursors.get(&rec)?;
        let (params, indices) = args.split_at_checked(layout.implicit - 1)?;
        let dependent = ty.free(id)
            || indices
                .iter()
                .any(|x| matches!(x, Local(i, _) if ty.free(*i)));
        let selector = if dependent {
            plan.probe = true;
            Some(Selector::new(env, family, params, layout, ty.free(id))?)
        } else {
            None
        };
        // Delay each result until selected. A branch may contain a host
        // operation, and even conversion must not expand all paths eagerly.
        let mut fields = BTreeMap::new();
        for path in &self.0 {
            let mut target = ty.clone();
            if let Some(selector) = &selector
                && !path.is_empty()
            {
                let selected = selector.follow(root, path, plan)?;
                // Substitute simultaneously. All projections mention the
                // original node and indices, not the other projections.
                target = selector.unpack(selected, indices, id, target)?;
            }
            fields.insert(Self::label(path), arrow(c("Nat"), target));
        }
        Some(call("Record", [Row(fields)]))
    }

    pub(super) fn read(&self, ih: &Term, path: &[usize], kind: Elimination) -> Term {
        if self.is_empty() {
            return ih.clone();
        }
        if kind == Elimination::Family {
            // Suffix closure guarantees that every read has a slot. The
            // empty path sorts first, so slot zero is always the result.
            let index = self
                .0
                .iter()
                .position(|p| p == path)
                .expect("history suffix");
            return ih.clone().app(Nat(index.into()));
        }
        Proj(Box::new(ih.clone()), Self::label(path)).app(Nat(0u8.into()))
    }

    pub(super) fn pack(&self, env: &Checker, body: Term, ih: &[Term], kind: Elimination) -> Term {
        if self.is_empty() {
            return body;
        }
        if kind == Elimination::Family {
            // Type cannot be a record field. Build a finite selector using
            // ordinary Nat elimination. Unreachable paths and out-of-range
            // queries get a total small default, never a fabricated type.
            let mut rest: Option<Term> = None;
            for path in self.0.iter().rev() {
                let value = match path.split_first() {
                    None => body.clone(),
                    Some((i, tail)) if *i < ih.len() => self.read(&ih[*i], tail, kind),
                    _ => c("Nat"),
                };
                let n = env.var();
                let next = rest.map_or_else(|| c("Nat"), |f| f.app(n.clone()));
                rest = Some(call(
                    "#family.Nat",
                    [value, lambdas([n, env.var()].into_iter(), next)],
                ));
            }
            return rest.expect("nonempty history");
        }
        // A missing child means the corresponding pattern cannot match.
        // Use the current result as a total, unforced default for that slot.
        let here = Lam(env.id(), String::new(), Box::new(body));
        Record(
            self.0
                .iter()
                .map(|path| {
                    let thunk = match path.split_first() {
                        Some((i, tail)) if *i < ih.len() => {
                            Proj(Box::new(ih[*i].clone()), Self::label(tail))
                        }
                        _ => here.clone(),
                    };
                    (Self::label(path), thunk)
                })
                .collect(),
        )
    }
}

// For a dependent result R x, the type at key p is R (follow x p).
// Generate ordinary recursors that inspect just the requested path. On a
// missing edge return the current node, exactly as `pack` does. An indexed
// selector packages its indices and, if needed, its value in nested Sigma
// pairs. Every inner domain can depend on the preceding indices.
struct Selector<'a> {
    env: &'a Checker,
    layout: &'a Recursor,
    start: Term,
    pairs: Vec<(Id, [Term; 2])>,
    value: bool,
}

impl<'a> Selector<'a> {
    fn new(
        env: &'a Checker,
        family: &str,
        params: &[Term],
        layout: &'a Recursor,
        value: bool,
    ) -> Option<Self> {
        let mut ty = env.globals[family].ty.clone();
        for param in params {
            let Pi(_, i, _, _, b) = ty else { return None };
            ty = env.subst(&b, i, param);
        }
        let mut result = call(family, params.iter().cloned());
        let mut fields = vec![];
        for _ in 0..layout.indices {
            let Pi(_, i, _, domain, b) = ty else {
                return None;
            };
            let id = env.id();
            let x = Local(id, String::new());
            ty = env.subst(&b, i, &x);
            fields.push((id, *domain));
            result = result.app(x);
        }
        if !value {
            result = fields.pop()?.1;
        }
        let mut pairs = vec![];
        for (id, domain) in fields.into_iter().rev() {
            let args = [domain, Lam(id, String::new(), Box::new(result))];
            result = call("#sort.Type.Type.Sigma", args.clone());
            pairs.push((id, args));
        }
        pairs.reverse();
        let motive = lambdas((0..=layout.indices).map(|_| env.var()), result);
        let start = call(&Elimination::Rec.name(family), params.iter().cloned()).app(motive);
        Some(Self {
            env,
            layout,
            start,
            pairs,
            value,
        })
    }

    fn unpack(&self, mut node: Term, indices: &[Term], id: Id, mut target: Term) -> Option<Term> {
        let mut bindings = vec![];
        let mut lets = vec![];
        // Bind each fst once. Substituting a whole projection under the
        // next Sigma's family would duplicate its binders and can grow
        // exponentially when later domains depend on several indices.
        for (index, (slot, args)) in indices.iter().zip(&self.pairs) {
            let Local(i, _) = index else { return None };
            let args = args.clone().map(|a| self.env.specialize(a, &bindings));
            let fst = call("#sort.Type.Type.fst", args.clone()).app(node.clone());
            node = call("#sort.Type.Type.snd", args).app(node);
            let x = self.env.var();
            target = self.env.subst(&target, *i, &x);
            bindings.push((*slot, x.clone()));
            lets.push((x, fst));
        }
        let last = if self.value {
            id
        } else {
            let Local(i, _) = indices.last()? else {
                return None;
            };
            *i
        };
        target = self.env.subst(&target, last, &node);
        for (x, fst) in lets.into_iter().rev() {
            target = lambdas([x].into_iter(), target).app(fst);
        }
        Some(target)
    }

    fn pack(&self, indices: &[Term], node: &Term) -> Option<Term> {
        let mut bindings = vec![];
        let mut pairs = vec![];
        for ((id, args), index) in self.pairs.iter().zip(indices) {
            let args = args.clone().map(|a| self.env.specialize(a, &bindings));
            pairs.push(call("#sort.Type.Type.Pair", args).app(index.clone()));
            bindings.push((*id, index.clone()));
        }
        let end = if self.value { node } else { indices.last()? };
        Some(pairs.into_iter().rev().fold(end.clone(), |x, f| f.app(x)))
    }

    fn follow(&self, node: &Column, path: &[usize], plan: &mut Plan) -> Option<Term> {
        let (params, indices) = node
            .ty
            .named()
            .1
            .split_at_checked(self.layout.implicit - 1)?;
        let Some((ordinal, tail)) = path.split_first() else {
            return self.pack(indices, &node.value);
        };
        let mut term = self.start.clone();
        for (ctor, _) in &self.layout.branches {
            plan.budget = plan.budget.checked_sub(1)?;
            let handler = Handler::open(self.env, ctor, params)?;
            let body = match handler.children.get(*ordinal) {
                Some(i) => self.follow(&handler.fields[*i], tail, plan)?,
                None => self.follow(&handler.node, &[], plan)?,
            };
            let fields = handler.fields.into_iter().map(|f| f.value);
            let unused = handler.children.iter().map(|_| self.env.var());
            term = term.app(lambdas(fields.chain(unused), body));
        }
        Some(
            indices
                .iter()
                .cloned()
                .fold(term, Term::app)
                .app(node.value.clone()),
        )
    }
}
