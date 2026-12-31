//! Elaboration only. Conversion and pattern refinement never assign metas.
use super::*;

impl Checker {
    // Only a fresh variable shared by both sides of a product comparison
    // may be abstracted. A call-site local or a literal is just one sample.
    pub(super) fn compare_ranges<R>(
        &mut self,
        i: Id,
        b: &Term,
        j: Id,
        y: &Term,
        compare: fn(&mut Self, &Term, &Term) -> R,
    ) -> R {
        if self.predicate_metas.is_empty() {
            let (b, y) = self.open_both(i, b, j, y);
            return compare(self, &b, &y);
        }
        let id = self.id();
        let rigid = Local(id, "x".into());
        let (b, y) = (self.subst(b, i, &rigid), self.subst(y, j, &rigid));
        self.comparison_binders.push(id);
        let result = compare(self, &b, &y);
        self.comparison_binders.pop();
        result
    }

    // Unary pattern constraint ?p x = body. Do not solve flex-flex
    // equations or capture another comparison binder: solve checks the
    // original scope after x has been bound by the proposed lambda.
    pub(super) fn infer_predicate(&mut self, pattern: &Term, body: &Term) -> bool {
        let (Meta(p), [Local(x, name)]) = pattern.split() else {
            return false;
        };
        if !self.predicate_metas.contains(p)
            || self.solutions.contains_key(p)
            || !self.comparison_binders.contains(x)
            || body.metas()
        {
            return false;
        }
        self.solve(*p, &Lam(*x, name.clone(), Box::new(body.clone())))
    }

    // Invert only a single Type -> Type slot against a known head with a
    // final Type parameter. Preserve a fixed prefix (e.g. State Nat) before
    // conversion can unfold it to an unrelated arrow or record.
    pub(super) fn constructor_application(&self, t: &Term) -> bool {
        matches!(t.split(),(Meta(id),[_]) if self.constructors_inferred.contains(id))
    }
    pub(super) fn constructor_parts(&self, t: &Term) -> Option<(Term, Term)> {
        let (head, args) = t.split();
        let (last, prefix) = args.split_last()?;
        let f = self.constructor_head(head, prefix)?;
        Some((f, last.clone()))
    }
    fn constructor_head(&self, head: &Term, prefix: &[Term]) -> Option<Term> {
        let mut ty = match head {
            Const(n) => self.globals.get(n)?.ty.clone(),
            Local(..) => self.locals.iter().find(|b| &b.value == head)?.ty.clone(),
            Meta(i) if self.constructors_inferred.contains(i) && prefix.is_empty() => {
                return Some(head.clone());
            }
            _ => return None,
        };
        for v in prefix {
            let Pi(_, i, _, _, b) = ty else { return None };
            ty = self.subst(&b, i, v);
        }
        dictionary::unary(&ty).then(|| prefix.iter().cloned().fold(head.clone(), Term::app))
    }
    fn unify_head(&mut self, f: &Term, g: &Term) -> bool {
        if f == g {
            return true;
        }
        match (f, g) {
            (Meta(i), Meta(j)) if i < j => self.solve(*j, f),
            (Meta(i), t) | (t, Meta(i)) => self.solve(*i, t),
            _ => self.unify(f, g),
        }
    }

    pub(crate) fn unify(&mut self, a: &Term, b: &Term) -> bool {
        if a == b {
            return true;
        }
        // At a rigid proposition-indexed family (e.g. Dec), infer a bare
        // parameter from the actual typed index, not its simplified result.
        // Simplification can consume arithmetic laws or stop halfway through
        // a large decision, leaving an index replay cannot reconstruct.
        if let ((Const(f), [x]), (Const(g), [y])) = (a.split(), b.split())
            && f == g
            && let (Meta(i), index) | (index, Meta(i)) = (x, y)
            && !index.metas()
            && self.family_branches(f).is_some()
            && matches!(self.globals.get(f).map(|b| &b.ty),
                Some(Pi(Mode::Explicit, _, _, dom, _)) if dom.named() == ("Prop", &[]))
            && (self.solutions.get(i) == Some(index)
                || (!self.solutions.contains_key(i) && self.solve(*i, index)))
        {
            return true;
        }
        // Walk the typed spine *before* normalizing. A named callback such
        // as Nat -> State Nat Nat, or a family argument Monad (State Nat),
        // otherwise loses the constructor under a product or record.
        let higher = |t: &Term| {
            !self.constructors_inferred.is_empty()
                && t.any(&|v| matches!(v,Meta(i) if self.constructors_inferred.contains(i)))
        };
        if higher(a) || higher(b) {
            let (x, y) = (self.zonk(a), self.zonk(b));
            if x == y {
                return true;
            }
            match (&x, &y) {
                (Pi(m, i, _, a, b), Pi(n, j, _, u, v)) if m == n => {
                    return self.unify(a, u) && self.compare_ranges(*i, b, *j, v, Self::unify);
                }
                (Meta(i), head) | (head, Meta(i)) if self.constructors_inferred.contains(i) => {
                    let (f, args) = head.split();
                    if self.constructor_head(f, args).is_some() {
                        return self.unify_head(&x, &y);
                    }
                    return false;
                }
                (App(f, xs), App(g, ys))
                    if f == g
                        && xs.len() == ys.len()
                        && matches!(&**f,Const(n) if self.globals.contains_key(n)) =>
                {
                    return xs.iter().zip(ys).all(|(u, v)| self.unify(u, v));
                }
                _ => (),
            }
            if self.constructor_application(&x) || self.constructor_application(&y) {
                let parts = |t: &Term| {
                    self.constructor_parts(t)
                        .or_else(|| self.constructor_parts(&self.expose_alias(t)))
                };
                if let (Some((f, u)), Some((g, v))) = (parts(&x), parts(&y)) {
                    return self.unify_head(&f, &g) && self.unify(&u, &v);
                }
            }
        }
        // Infer equality endpoints from the typed expressions, not their
        // normal forms. Unfolding can erase certificates, annotations and named
        // matches that are needed when replay checks the inserted terms.
        if let (("=", [t, x, y]), ("=", [u, l, r])) = (a.named(), b.named()) {
            return self.unify(t, u) && self.endpoint(x, l) && self.endpoint(y, r);
        }
        let (a, b) = (self.simplify(a), self.simplify(b));
        if a == b {
            return true;
        }
        if self.infer_predicate(&a, &b) || self.infer_predicate(&b, &a) {
            return true;
        }
        match (&a, &b) {
            (Meta(i), Meta(j)) if i < j => self.solve(*j, &a),
            (Meta(i), x) | (x, Meta(i)) => self.solve(*i, x),
            (Pi(m, i, _, a, b), Pi(k, j, _, x, y)) if m == k => {
                self.unify(a, x) && self.compare_ranges(*i, b, *j, y, Self::unify)
            }
            (Lam(i, _, b), Lam(j, _, y)) => {
                let (b, y) = self.open_both(*i, b, *j, y);
                self.unify(&b, &y)
            }
            (App(f, xs), App(g, ys)) if xs.len() == ys.len() => {
                // A common result type does not determine the domains of two
                // unknown functions. Infer through a shared typed head only;
                // overloaded primitives with erased domains need conversion.
                let typed = match &**f {
                    Local(..) => true,
                    Const(n) => self.globals.contains_key(n) || n == "=",
                    _ => false,
                };
                if f == g && typed {
                    xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
                } else {
                    self.compatible(&a, &b)
                }
            }
            // A constructor with an unknown tail cannot yet compact to a
            // literal. Match one cell without guessing the element type.
            (List(xs), app @ App(..)) | (app @ App(..), List(xs))
                if let (naktam_core::compact::CONS, [_, head, tail]) = app.named()
                    && let Some((x, rest)) = xs.split_first() =>
            {
                self.unify(head, x) && self.unify(tail, &List(rest.to_vec()))
            }
            (List(xs), List(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
            }
            (Nat(n), t) | (t, Nat(n)) => match self.offset(t) {
                Some((x, k)) if n >= k => self.unify(x, &Nat(n - k)),
                _ => false,
            },
            _ => false,
        }
    }
    fn endpoint(&mut self, a: &Term, b: &Term) -> bool {
        // A map read can still mention a solved element type. Through
        // `sym` even the whole endpoint can be a solved meta. Substitute
        // both sides without reducing the read and losing its Member proof.
        if matches!((a, b), (Meta(_), _) | (_, Meta(_)))
            && let (Meta(i), v) | (v, Meta(i)) = (self.zonk(a), self.zonk(b))
            && !v.metas()
            && self.solve(i, &v)
        {
            return true;
        }
        self.unify(a, b)
    }
    pub(super) fn solve(&mut self, id: Id, t: &Term) -> bool {
        if self.small.contains(&id) {
            if self.large(t) {
                return false;
            }
            if let Meta(j) = t {
                self.small.insert(*j);
            }
        }
        // Do not let a metavariable escape its binder scope, directly or via another meta.
        if t.any(&|v| matches!(v,Meta(j) if *j==id)) {
            return false;
        }
        let scope = self.scopes.get(&id).copied().unwrap_or(id);
        if !t.scoped(scope) {
            return false;
        }
        fn constrain(t: &Term, scope: Id, scopes: &mut BTreeMap<Id, Id>) {
            if let Meta(j) = t {
                scopes
                    .entry(*j)
                    .and_modify(|v| *v = (*v).min(scope))
                    .or_insert(scope);
            } else {
                t.children(|v| constrain(v, scope, scopes));
            }
        }
        constrain(t, scope, &mut self.scopes);
        // Unfolding a partially applied family twice can nest two copies
        // of its lambda. Replay requires distinct binder IDs along a path,
        // even when neither copy captures a free local of the other.
        let solution = if let Lam(i, name, body) = t
            && body.any(&|x| matches!(x, Lam(j, ..) | Pi(_, j, ..) if i == j))
        {
            let j = self.id();
            Lam(
                j,
                name.clone(),
                Box::new(self.subst(body, *i, &Local(j, name.clone()))),
            )
        } else {
            t.clone()
        };
        self.solutions.insert(id, solution);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn predicate_constraints_do_not_solve_unknowns_in_terms_of_one_another() {
        let mut checker = Checker::default();
        let predicate = arrow(c("Nat"), c("Prop"));
        let p = checker.implicit(&predicate);
        let q = checker.implicit(&predicate);
        let product = |id, f: Term| {
            Pi(
                Mode::Explicit,
                id,
                "n".into(),
                Box::new(c("Nat")),
                Box::new(f.app(Local(id, "n".into()))),
            )
        };
        let lhs = product(checker.id(), p);
        let rhs = product(checker.id(), q);
        assert!(!checker.unify(&lhs, &rhs));
        assert!(checker.solutions.is_empty());
        assert!(checker.comparison_binders.is_empty());
    }
}
