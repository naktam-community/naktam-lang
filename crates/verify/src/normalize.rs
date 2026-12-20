use super::*;
use Term::*;
use naktam_core::compact;
use num_bigint::BigUint;

// A flat list loop can do bounded work per position without spending the
// whole unfolding budget. Only the outermost loop gets this allowance:
// invoking another comparison from a comparator cannot refill it recursively.
struct Fuel {
    steps: usize,
    in_loop: bool,
}
impl Fuel {
    fn new() -> Self {
        Self {
            steps: 4096,
            in_loop: false,
        }
    }

    fn element<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.in_loop {
            return f(self);
        }
        let mut local = Self {
            steps: self.steps + 32,
            in_loop: true,
        };
        let result = f(&mut local);
        self.steps = self.steps.min(local.steps);
        result
    }
}

impl Checker {
    // Two unfoldings of even a single checked definition can put a free
    // local from one copy under a binder of the other. Rename that binder
    // before descending, using the same fresh supply as rigid comparison.
    pub(super) fn subst(&self, t: &Term, id: Id, value: &Term) -> Term {
        if id == 0 {
            return t.clone();
        }
        let under = |i: Id, name: &str, body: &Term| {
            if i == id {
                (i, body.clone())
            } else if i != 0 && value.free(i) && body.free(id) {
                let j = self.id();
                let renamed = self.subst(body, i, &Local(j, name.into()));
                (j, self.subst(&renamed, id, value))
            } else {
                (i, self.subst(body, id, value))
            }
        };
        match t {
            Local(i, _) if *i == id => value.clone(),
            Lam(i, n, b) => {
                let (i, b) = under(*i, n, b);
                Lam(i, n.clone(), Box::new(b))
            }
            Pi(m, i, n, a, b) => {
                let (i, b) = under(*i, n, b);
                Pi(
                    m.clone(),
                    i,
                    n.clone(),
                    Box::new(self.subst(a, id, value)),
                    Box::new(b),
                )
            }
            _ => t.map_children(|x| self.subst(x, id, value)),
        }
    }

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
        self.reduce(t, 0, &mut Fuel::new())
    }
    // Compute only on canonical inputs. A stuck eliminator is neutral, never a proof.
    fn reduce(&self, t: &Term, depth: usize, fuel: &mut Fuel) -> Term {
        if depth >= 96 || fuel.steps == 0 {
            return self.zonk(t);
        }
        fuel.steps -= 1;
        let mut next = |x: &Term| self.reduce(x, depth + 1, fuel);
        match t {
            Ann(x, _) => return next(x),
            Certificate(_) => return c("#proof"),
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
            Const(n) if n == compact::ZERO => return Nat(0u8.into()),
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
                    if n == compact::LIST_COMPARE
                        && let [_, compare, List(left), List(right)] = xs.as_slice()
                        && self.defs.get(n).is_some_and(compact::list_comparison)
                    {
                        let result = compact::compare_pairs(left.iter(), right.iter(), |x, y| {
                            let test = compare.clone().app(x.clone()).app(y.clone());
                            match fuel.element(|f| self.reduce(&test, depth + 1, f)).named() {
                                ("True", []) => Ok(true),
                                ("False", []) => Ok(false),
                                _ => Err(()),
                            }
                        });
                        return match result {
                            Ok(true) => c("True"),
                            Ok(false) => c("False"),
                            Err(()) => App(Box::new(g), xs),
                        };
                    }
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
                        Lam(i, _, b) => Some(self.subst(b, *i, &x)),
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
    fn primitive(&self, op: &str, args: &[Term], depth: usize, fuel: &mut Fuel) -> Option<Term> {
        // Spines are flat. A fold, recursor or projection can return a
        // function; reduce its saturated prefix before applying the rest.
        let arity = match op {
            "#subst" => 7,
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
            ("#subst", [_, x, y, _, _, _, v]) if self.same_nf(x, y, depth, fuel) => v.clone(),
            ("+", [Nat(a), Nat(b)]) => Nat(a + b),
            ("*", [Nat(a), Nat(b)]) => Nat(a * b),
            ("-", [Nat(a), Nat(b)]) => Nat(if a > b { a - b } else { zero }),
            ("#nat.quotient", [Nat(a), Nat(b), _]) if b != &zero => Nat(a / b),
            ("+" | "-", [x, Nat(n)]) if n == &zero => x.clone(),
            ("+", [Nat(n), x]) if n == &zero => x.clone(),
            ("*", [_, Nat(n)]) | ("*", [Nat(n), _]) if n == &zero => Nat(zero),
            ("*", [x, Nat(n)]) if n == &BigUint::from(1u8) => x.clone(),
            ("-", [Nat(n), _]) if n == &zero => Nat(zero),
            ("-", [x, y]) if x == y => Nat(zero),
            // The defining equations at a symbolic successor. Never expand
            // a BigUint literal to a chain of successors.
            ("+", [x, y]) => call(
                "+",
                [
                    call("+", [x.clone(), inductive::successor(y)?.clone()]),
                    Nat(1u8.into()),
                ],
            ),
            ("*", [x, y]) => call(
                "+",
                [
                    call("*", [x.clone(), inductive::successor(y)?.clone()]),
                    x.clone(),
                ],
            ),
            ("#cmp.text", [Text(x), Text(y)]) => c(if x == y { "True" } else { "False" }),
            ("#cmp.concat", [List(xs)]) if xs.iter().all(|x| matches!(x, Text(_))) => Text(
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
            ("#row.schemaKeys", [s]) if let ("#row.relabel", [k, _, _]) = s.named() => {
                List(vec![k.clone()])
            }
            ("#row.schemaKeys", [Row(fs)]) => List(fs.keys().cloned().map(Text).collect()),
            ("#row.select", [s, Text(k)]) => select_field(s, k)?,
            ("#nix.hasPrefix", [Text(prefix), Text(value)]) => c(if value.starts_with(prefix) {
                "True"
            } else {
                "False"
            }),
            ("#row.relabel", [Text(k), Row(s), _]) if s.len() == 1 => {
                Row(BTreeMap::from([(k.clone(), s.get("value")?.clone())]))
            }
            ("#row.restrict", [_, Text(k), Record(fs)]) => Record(
                fs.get_key_value(k)
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .into_iter()
                    .collect(),
            ),
            ("#row.label", [_, Text(k), _, Record(s)]) if s.len() == 1 => {
                Record(BTreeMap::from([(k.clone(), s.get("value")?.clone())]))
            }
            ("#row.union", [Row(a), Row(b)]) => {
                let mut a = a.clone();
                a.extend(b.clone());
                Row(a)
            }
            ("#row.overlay", [_, _, Record(a), Record(b)]) => {
                let mut a = a.clone();
                a.extend(b.clone());
                Record(a)
            }
            (compact::SUCC, [n]) => call("+", [n.clone(), Nat(1u8.into())]),
            (compact::NIL, [_]) => List(vec![]),
            (compact::CONS, [_, v, List(xs)]) => {
                List(std::iter::once(v.clone()).chain(xs.clone()).collect())
            }
            _ => return self.reduce_recursor(op, args),
        })
    }
    // Neither binder's original ID is fresh at the comparison site. In
    // particular zero is an anonymous arrow, never a valid rigid local.
    pub(super) fn open_both(&self, i: Id, x: &Term, j: Id, y: &Term) -> (Term, Term) {
        let rigid = Local(self.id(), String::new());
        (self.subst(x, i, &rigid), self.subst(y, j, &rigid))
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
        a == b || self.same_nf(&self.nf(a), &self.nf(b), 0, &mut Fuel::new())
    }
    // Transport invokes conversion *inside* normalization. Share the caller's
    // budget when opening binders rather than restarting reduction recursively.
    fn same_nf(&self, a: &Term, b: &Term, depth: usize, fuel: &mut Fuel) -> bool {
        if a == b {
            return true;
        }
        if depth >= 96 || fuel.steps == 0 {
            return false;
        }
        fuel.steps -= 1;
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
}

// A neutral schema or label is not evidence of absence. Skip only known
// distinct labels, and stop at the first shadowing extension.
fn select_field(mut row: &Term, key: &str) -> Option<Term> {
    let original = row;
    let singleton = |a: &Term| Row(BTreeMap::from([(key.to_owned(), a.clone())]));
    while let ("#row.union", [rest, Row(patch)]) = row.named() {
        if let Some(a) = patch.get(key) {
            return Some(singleton(a));
        }
        row = rest;
    }
    match row {
        Row(fs) => Some(fs.get(key).map_or_else(|| Row(BTreeMap::new()), singleton)),
        _ if row != original => Some(call("#row.select", [row.clone(), Text(key.to_owned())])),
        _ => None,
    }
}
