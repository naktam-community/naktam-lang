//! Elaboration only. Conversion and pattern refinement never assign metas.
use super::*;

impl Checker {
    pub(crate) fn unify(&mut self, a: &Term, b: &Term) -> bool {
        if a == b {
            return true;
        }
        // Infer equality endpoints from the typed expressions, not their
        // normal forms. Unfolding can erase guards, annotations and named
        // matches that are needed when replay checks the inserted terms.
        if let (("=", [t, x, y]), ("=", [u, l, r])) = (a.named(), b.named()) {
            return self.unify(t, u) && self.endpoint(x, l) && self.endpoint(y, r);
        }
        let (a, b) = (self.nf(a), self.nf(b));
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Meta(i), Meta(j)) if i < j => self.solve(*j, &a),
            (Meta(i), x) | (x, Meta(i)) => self.solve(*i, x),
            (Pi(m, i, _, a, b), Pi(k, j, _, x, y)) if m == k => {
                let (b, y) = self.open_both(*i, b, *j, y);
                self.unify(a, x) && self.unify(&b, &y)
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
                    Const(n) => {
                        self.globals.contains_key(n)
                            || matches!(
                                n.as_str(),
                                "=" | "+" | "-" | "*" | "/" | ">" | ">=" | "<" | "<=" | "#concat"
                            )
                    }
                    _ => false,
                };
                if f == g && typed {
                    xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
                } else {
                    self.defeq(&a, &b)
                }
            }
            (List(xs), List(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
            }
            (Row(xs), Row(ys)) | (Record(xs), Record(ys)) if xs.len() == ys.len() => xs
                .iter()
                .all(|(k, v)| ys.get(k).is_some_and(|y| self.unify(v, y))),
            // Equal projections do not imply equal record types or values.
            (Proj(x, k), Proj(y, l)) => k == l && self.defeq(x, y),
            (Nat(n), t) | (t, Nat(n)) => match t.named() {
                ("+", [x, Nat(k)]) if n >= k => self.unify(x, &Nat(n - k)),
                _ => false,
            },
            _ => false,
        }
    }
    fn endpoint(&mut self, a: &Term, b: &Term) -> bool {
        if let (Meta(i), v) | (v, Meta(i)) = (a, b)
            && !self.solutions.contains_key(i)
            && !v.metas()
            && self.solve(*i, v)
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
        self.solutions.insert(id, t.clone());
        true
    }
}
