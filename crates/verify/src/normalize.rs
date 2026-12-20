use super::*;
use Term::*;
use num_bigint::BigUint;

impl Checker {
    pub(super) fn zonk(&self, t: &Term) -> Term {
        if let Meta(i) = t
            && let Some(v) = self.solutions.get(i)
        {
            return self.zonk(v);
        }
        if !t.metas() {
            return t.clone();
        }
        t.map_children(|x| self.zonk(x))
    }
    pub(super) fn nf(&self, t: &Term) -> Term {
        self.reduce(t, 0, &mut 4096)
    }
    // Compute only on canonical inputs. A stuck eliminator is neutral, never a proof.
    fn reduce(&self, t: &Term, depth: usize, fuel: &mut usize) -> Term {
        if depth >= 96 || *fuel == 0 {
            return self.zonk(t);
        }
        *fuel -= 1;
        let mut next = |x: &Term| self.reduce(x, depth + 1, fuel);
        match t {
            Ann(x, _) => return next(x),
            Local(i, _) => {
                if let Some(v) = self.let_values.get(i) {
                    return next(v);
                }
            }
            Meta(i) => {
                if let Some(v) = self.solutions.get(i) {
                    return next(v);
                }
            }
            Const(n) => {
                if !self.recursive.contains_key(n)
                    && let Some(v) = self.defs.get(n)
                {
                    // Manifests computed by folds recur in many dependent types.
                    // Only memoize closed globals reducing to literal text lists:
                    // no unsolved metas, local assumptions or stuck eliminators.
                    if matches!(v, App(..) | Const(_)) {
                        if let Some(list) = self.text_lists.borrow().get(n) {
                            return list.clone();
                        }
                        let value = next(v);
                        if matches!(&value, List(xs) if xs.iter().all(|x| matches!(x, Text(_)))) {
                            self.text_lists
                                .borrow_mut()
                                .insert(n.clone(), value.clone());
                        }
                        return value;
                    }
                    return next(v);
                }
            }
            Proj(v, k) => {
                // Project known records before normalizing unrelated fields. In
                // particular, a module can contain many large recipe plans.
                let record = match &**v {
                    Const(n) if !self.recursive.contains_key(n) => self.defs.get(n),
                    Local(i, _) => self.let_values.get(i),
                    other => Some(other),
                };
                if let Some(Record(fields)) = record
                    && let Some(field) = fields.get(k)
                {
                    return next(field);
                }
                let r = next(v);
                if let Record(fs) = &r
                    && let Some(x) = fs.get(k)
                {
                    return x.clone();
                }
                return Proj(Box::new(r), k.clone());
            }
            App(f, args) => {
                let mut xs: Vec<_> = args.iter().map(&mut next).collect();
                let mut g = next(f);
                if let App(h, mut prev) = g {
                    prev.append(&mut xs);
                    xs = prev;
                    g = *h;
                }
                if let Const(n) = &g {
                    if let Some(i) = self.recursive.get(n)
                        && let Some(x) = xs.get(*i)
                        && self.is_constructor(x)
                        && let Some(v) = self.defs.get(n)
                    {
                        g = v.clone()
                    } else if let Some(v) = self.primitive(n, &xs, depth + 1, fuel) {
                        return self.reduce(&v, depth + 1, fuel);
                    }
                }
                let mut iter = xs.into_iter();
                if let Some(x) = iter.next() {
                    let step = match &g {
                        Lam(i, _, b) => Some(b.subst(*i, &x)),
                        Case(arms) if self.is_constructor(&x) => self.select(arms, &x),
                        _ => None,
                    };
                    return if let Some(v) = step {
                        self.reduce(&iter.fold(v, Term::app), depth + 1, fuel)
                    } else {
                        iter.fold(g.app(x), Term::app)
                    };
                }
                return g;
            }
            // Delay lambda bodies until application; equality opens both with one rigid local.
            Lam(..) | Case(_) => return self.zonk(t),
            _ => return t.map_children(next),
        }
        t.clone()
    }
    fn primitive(&self, op: &str, args: &[Term], depth: usize, fuel: &mut usize) -> Option<Term> {
        // Spines are flat. A fold, recursor or projection can return a
        // function; reduce its saturated prefix before applying the rest.
        let arity = match op {
            "fst" | "snd" => 1,
            "foldNat" => 4,
            "foldList" => 5,
            "transport" | "rewrite" => 6,
            "cast" => 4,
            _ => self.recursors.get(op).map_or(args.len(), |r| {
                r.implicit + r.branches.len() + r.indices + 1
            }),
        };
        if args.len() > arity {
            let (prefix, rest) = args.split_at(arity);
            let head = self.primitive(op, prefix, depth, fuel)?;
            return Some(rest.iter().cloned().fold(head, Term::app));
        }
        let zero = BigUint::default();
        Some(match (op, args) {
            // An erased witness can be evidence from local hypotheses. Only
            // matching endpoints justify computation during conversion.
            ("transport" | "rewrite", [_, x, y, _, _, v]) | ("cast", [x, y, _, v])
                if self.same_nf(x, y, depth, fuel) =>
            {
                v.clone()
            }
            ("+", [Nat(a), Nat(b)]) => Nat(a + b),
            ("*", [Nat(a), Nat(b)]) => Nat(a * b),
            ("-", [Nat(a), Nat(b)]) => Nat(if a > b { a - b } else { zero }),
            ("/", [Nat(a), Nat(b)]) | ("divide", [Nat(a), Nat(b), _]) if b != &zero => Nat(a / b),
            ("+" | "-", [x, Nat(n)]) if n == &zero => x.clone(),
            ("+", [Nat(n), x]) if n == &zero => x.clone(),
            ("*", [_, Nat(n)]) | ("*", [Nat(n), _]) if n == &zero => Nat(zero),
            ("*", [x, Nat(n)]) if n == &BigUint::from(1u8) => x.clone(),
            ("==" | "!=", [a, b]) => c(if equal_values(a, b)? == (op == "==") {
                "True"
            } else {
                "False"
            }),
            ("#concat", xs) if xs.iter().all(|x| matches!(x, Text(_))) => Text(
                xs.iter()
                    .filter_map(|x| {
                        if let Text(s) = x {
                            Some(s.as_str())
                        } else {
                            None
                        }
                    })
                    .collect(),
            ),
            ("fst" | "snd", [pair]) => match pair.named() {
                ("Pair", [a, b]) => {
                    if op == "fst" {
                        a.clone()
                    } else {
                        b.clone()
                    }
                }
                _ => return None,
            },
            ("extend", [Text(k), v, Row(r)]) => {
                let mut r = r.clone();
                r.insert(k.clone(), v.clone());
                Row(r)
            }
            ("insert", [Text(k), v, Record(r)]) => {
                let mut r = r.clone();
                r.insert(k.clone(), v.clone());
                Record(r)
            }
            ("overlay" | "merge" | "override", [Record(a), Record(b)]) => {
                let mut a = a.clone();
                a.extend(b.clone());
                Record(a)
            }
            ("listCons", [_, v, List(xs)]) => {
                List(std::iter::once(v.clone()).chain(xs.clone()).collect())
            }
            ("foldNat", [a, z, f, Nat(n)]) => {
                if n == &zero {
                    z.clone()
                } else {
                    let pred = Nat(n - 1u8);
                    f.clone()
                        .app(pred.clone())
                        .app(call(op, [a.clone(), z.clone(), f.clone(), pred]))
                }
            }
            ("foldList", [a, b, f, z, List(xs)]) => {
                if let Some((x, rest)) = xs.split_first() {
                    f.clone().app(x.clone()).app(call(
                        op,
                        [
                            a.clone(),
                            b.clone(),
                            f.clone(),
                            z.clone(),
                            List(rest.to_vec()),
                        ],
                    ))
                } else {
                    z.clone()
                }
            }
            _ => return self.reduce_recursor(op, args),
        })
    }
    // Neither binder's original ID is fresh at the comparison site. In
    // particular zero is an anonymous arrow, never a valid rigid local.
    fn open_both(&self, i: Id, x: &Term, j: Id, y: &Term) -> (Term, Term) {
        let rigid = Local(self.id(), String::new());
        (x.subst(i, &rigid), y.subst(j, &rigid))
    }

    pub(super) fn unify(&mut self, a: &Term, b: &Term) -> bool {
        if a == b {
            return true;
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
                                "=" | "+"
                                    | "-"
                                    | "*"
                                    | "/"
                                    | ">"
                                    | ">="
                                    | "<"
                                    | "<="
                                    | "#concat"
                                    | "Sigma"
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
    pub(super) fn large(&self, t: &Term) -> bool {
        match self.nf(t) {
            Const(n) => n == "Type" || n == "#Kind",
            Pi(_, _, _, a, b) => self.large(&a) || self.large(&b),
            _ => false,
        }
    }
    /// Closed conversion never assigns an inference variable while proving a goal.
    pub(super) fn defeq(&self, a: &Term, b: &Term) -> bool {
        a == b || self.same_nf(&self.nf(a), &self.nf(b), 0, &mut 4096)
    }
    // Transport invokes conversion *inside* normalization. Share the caller's
    // budget when opening binders rather than restarting reduction recursively.
    fn same_nf(&self, a: &Term, b: &Term, depth: usize, fuel: &mut usize) -> bool {
        if a == b {
            return true;
        }
        if depth >= 96 || *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let mut same = |x: &Term, y: &Term| self.same_nf(x, y, depth + 1, fuel);
        match (a, b) {
            (Pi(m, i, _, a, b), Pi(k, j, _, x, y)) if m == k => {
                let (b, y) = self.open_both(*i, b, *j, y);
                same(a, x) && same(&b, &y)
            }
            (Lam(i, _, x), Lam(j, _, y)) => {
                let (x, y) = self.open_both(*i, x, *j, y);
                let x = self.reduce(&x, depth + 1, fuel);
                let y = self.reduce(&y, depth + 1, fuel);
                self.same_nf(&x, &y, depth + 1, fuel)
            }
            (App(f, xs), App(g, ys)) if xs.len() == ys.len() => {
                same(f, g) && xs.iter().zip(ys).all(|(x, y)| same(x, y))
            }
            (List(xs), List(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).all(|(x, y)| same(x, y))
            }
            (Row(xs), Row(ys)) | (Record(xs), Record(ys)) if xs.len() == ys.len() => xs
                .iter()
                .all(|(k, v)| ys.get(k).is_some_and(|y| same(v, y))),
            (Proj(x, k), Proj(y, l)) => k == l && same(x, y),
            _ => false,
        }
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

// Mirror the evaluator's computational equality for canonical comparable data.
// A neutral argument (including contextual text) is not a known inequality.
fn equal_values(a: &Term, b: &Term) -> Option<bool> {
    match (a, b) {
        (Nat(a), Nat(b)) => Some(a == b),
        (Text(a), Text(b)) => Some(a == b),
        (List(xs), List(ys)) => {
            if xs.len() != ys.len() {
                return Some(false);
            }
            for (x, y) in xs.iter().zip(ys) {
                if !equal_values(x, y)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        _ => match (a.named(), b.named()) {
            (("True" | "False", []), ("True" | "False", [])) => Some(a == b),
            (("None", [_]), ("None", [_])) => Some(true),
            (("Some", [_, x]), ("Some", [_, y])) => equal_values(x, y),
            (("Some", [_, _]), ("None", [_])) | (("None", [_]), ("Some", [_, _])) => Some(false),
            _ => None,
        },
    }
}
