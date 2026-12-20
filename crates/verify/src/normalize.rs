use super::*;
use Term::*;
use naktam_core::compact;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reduction {
    Compute,
    WithLaws,
}

// A flat list loop can do bounded work per position without spending the
// whole unfolding budget. Only the outermost loop gets this allowance:
// invoking another comparison from a comparator cannot refill it recursively.
pub(super) struct Fuel {
    mode: Reduction,
    steps: usize,
    in_loop: bool,
}
impl Fuel {
    fn new(mode: Reduction) -> Self {
        Self {
            mode,
            steps: 4096,
            in_loop: false,
        }
    }

    fn element<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.in_loop {
            return f(self);
        }
        let mut local = Self {
            mode: self.mode,
            steps: self.steps + 32,
            in_loop: true,
        };
        let result = f(&mut local);
        self.steps = self.steps.min(local.steps);
        result
    }
}

impl Normalize for Checker {
    fn global_type(&self, name: &str) -> Option<&Term> {
        self.globals.get(name).map(|b| &b.ty)
    }
    fn solution(&self, id: &Id) -> Option<&Term> {
        self.solutions.get(id)
    }
    fn match_pattern(&self, arms: &[(Pattern, Term)], x: &Term) -> Option<Term> {
        self.select(arms, x)
    }
    fn equation(&self, name: &str, args: &[Term]) -> Option<Term> {
        self.rewrite(name, args)
    }
    fn law_cache(&self) -> &RefCell<BTreeMap<String, Term>> {
        &self.simplified_text_lists
    }
    fn has_rewrites(&self) -> bool {
        !self.arithmetic_laws.is_empty()
    }
}
// Only elaboration implements optional resolution, pattern and rewrite hooks.
pub(super) trait Normalize: std::ops::Deref<Target = State> + Sized {
    fn global_type(&self, name: &str) -> Option<&Term>;
    fn compact_enabled(&self) -> bool {
        self.steps.is_some()
    }
    fn solution(&self, _: &Id) -> Option<&Term> {
        None
    }
    fn match_pattern(&self, _: &[(Pattern, Term)], _: &Term) -> Option<Term> {
        None
    }
    fn equation(&self, _: &str, _: &[Term]) -> Option<Term> {
        None
    }
    fn has_rewrites(&self) -> bool {
        false
    }
    fn law_cache(&self) -> &RefCell<BTreeMap<String, Term>> {
        &self.text_lists
    }

    fn compact_integer(&self, name: &str) -> bool {
        self.compact_enabled() && matches!(name, "+" | "-" | "*" | compact::QUOTIENT)
    }

    // Two unfoldings of even a single checked definition can put a free
    // local from one copy under a binder of the other. Rename that binder
    // before descending, using the same fresh supply as rigid comparison.
    fn subst(&self, t: &Term, id: Id, value: &Term) -> Term {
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

    fn zonk(&self, t: &Term) -> Term {
        if let Meta(i) = t
            && let Some(v) = self.solution(i)
        {
            return self.zonk(v);
        }
        if !t.metas() {
            return t.clone();
        }
        t.map_children(|x| self.zonk(x))
    }
    fn nf(&self, t: &Term) -> Term {
        self.reduce(t, 0, &mut Fuel::new(Reduction::Compute))
    }

    // Explicit compatibility operation. No checked equations enter ordinary
    // reduction, including computations beneath binders or inside callbacks.
    fn simplify(&self, t: &Term) -> Term {
        if !self.has_rewrites() {
            return self.nf(t);
        }
        self.reduce(t, 0, &mut Fuel::new(Reduction::WithLaws))
    }
    // Compute only on canonical inputs. A stuck eliminator is neutral, never a proof.
    fn reduce(&self, t: &Term, depth: usize, fuel: &mut Fuel) -> Term {
        // Atomic literals cannot reduce or contain metas. Traversing a flat
        // literal list should not consume the budget for its enclosing call.
        if matches!(t, Nat(_) | Text(_)) {
            return t.clone();
        }
        if depth >= 96 || fuel.steps == 0 {
            return self.zonk(t);
        }
        fuel.steps -= 1;
        let mode = fuel.mode;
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
                if let Some(v) = self.solution(i) {
                    return next(v);
                }
            }
            Const(n) if n == compact::ZERO => return Nat(0u8.into()),
            Const(n) => {
                if !(self.compact_pairs && compact::list_operation(n))
                    && !self.compact_integer(n)
                    && let Some(v) = self.defs.get(n)
                {
                    // Manifests computed by folds recur in many dependent types.
                    // Only memoize closed globals reducing to literal text lists:
                    // no unsolved metas, local assumptions or stuck eliminators.
                    if matches!(v, App(..) | Const(_)) {
                        // A result obtained using theorem rewrites may not
                        // be reused by computational conversion.
                        let cache = match mode {
                            Reduction::Compute => &self.text_lists,
                            Reduction::WithLaws => self.law_cache(),
                        };
                        if let Some(list) = cache.borrow().get(n) {
                            return list.clone();
                        }
                        let value = next(v);
                        if matches!(&value, List(xs) if xs.iter().all(|x| matches!(x, Text(_)))) {
                            cache.borrow_mut().insert(n.clone(), value.clone());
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
                    Const(n) => self.defs.get(n),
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
                // A nullary branch is not a lambda. Select on the scrutinee
                // before reducing the handlers, or a nested countdown forces
                // both recursive alternatives at every step. The neutral case
                // still needs a normalized spine for comparison.
                if let Const(n) = &**f
                    && let Some(rec) = self.recursors.get(n)
                    && rec.kind != Elimination::Fold
                {
                    let pos = rec.implicit + rec.branches.len() + rec.indices;
                    if let Some(scrutinee) = args.get(pos) {
                        let value = next(scrutinee);
                        if let Some(head) = self.reduce_recursor(n, rec, &args[..pos], &value) {
                            let step = args[pos + 1..].iter().cloned().fold(head, Term::app);
                            return self.reduce(&step, depth + 1, fuel);
                        }
                        let mut xs: Vec<_> = args[..pos].iter().map(&mut next).collect();
                        xs.push(value);
                        xs.extend(args[pos + 1..].iter().map(next));
                        return App(f.clone(), xs);
                    }
                }
                let mut xs: Vec<_> = args.iter().map(&mut next).collect();
                let mut g = next(f);
                if let App(h, mut prev) = g {
                    prev.append(&mut xs);
                    xs = prev;
                    g = *h;
                }
                if let Const(n) = &g {
                    if mode == Reduction::WithLaws
                        && let Some(value) = self.equation(n, &xs)
                    {
                        return value;
                    }
                    if let Some(value) = self.integer(n, &xs) {
                        return value;
                    }
                    if self.compact_integer(n)
                        && let [x, y] = xs.as_slice()
                        && let Some(step) = self.constructor_step(n, x, y)
                    {
                        return self.reduce(&step, depth + 1, fuel);
                    }
                    if self.compact_pairs
                        && compact::list_operation(n)
                        && let Some(body) = self.defs.get(n)
                    {
                        match (n.as_str(), xs.as_slice()) {
                            (compact::SAME_LENGTH, [_, List(left), List(right)]) => {
                                return boolean(left.len() == right.len());
                            }
                            (compact::LIST_COMPARE, [_, compare, List(left), List(right)]) => {
                                let result =
                                    compact::compare_pairs(left.iter(), right.iter(), |x, y| {
                                        let test = compare.clone().app(x.clone()).app(y.clone());
                                        match fuel
                                            .element(|f| self.reduce(&test, depth + 1, f))
                                            .named()
                                        {
                                            ("True", []) => Ok(true),
                                            ("False", []) => Ok(false),
                                            _ => Err(()),
                                        }
                                    });
                                return match result {
                                    Ok(same) => boolean(same),
                                    Err(()) => App(Box::new(g), xs),
                                };
                            }
                            // Partial applications and open lists still unfold normally.
                            _ => g = body.clone(),
                        }
                    } else if let Some(v) = self.primitive(n, &xs, depth + 1, fuel) {
                        return self.reduce(&v, depth + 1, fuel);
                    }
                }
                if let Some(x) = xs.first() {
                    let step = match &g {
                        Lam(i, _, b) => Some(self.subst(b, *i, x)),
                        Case(_, arms) if self.is_constructor(x) => self.match_pattern(arms, x),
                        _ => None,
                    };
                    if let Some(v) = step {
                        let applied = xs.into_iter().skip(1).fold(v, Term::app);
                        return self.reduce(&applied, depth + 1, fuel);
                    }
                    // Unfolding a definition can expose a partial
                    // application. Otherwise the spine is already flat.
                    return if matches!(g, App(..)) {
                        xs.into_iter().fold(g, Term::app)
                    } else {
                        App(Box::new(g), xs)
                    };
                }
                return g;
            }
            // Delay lambda bodies until application; equality opens both with one rigid local.
            Lam(..) | Case(..) => return self.zonk(t),
            _ => return t.map_children(next),
        }
        t.clone()
    }
    fn primitive(&self, op: &str, args: &[Term], depth: usize, fuel: &mut Fuel) -> Option<Term> {
        // Spines are flat. A fold, recursor or projection can return a
        // function; reduce its saturated prefix before applying the rest.
        if let Some(rec) = self.recursors.get(op) {
            let arity = rec.implicit + rec.branches.len() + rec.indices + 1;
            let (prefix, rest) = args.split_at_checked(arity)?;
            let (value, prefix) = prefix.split_last()?;
            let head = self.reduce_recursor(op, rec, prefix, value)?;
            return Some(rest.iter().cloned().fold(head, Term::app));
        }
        Some(match (op, args) {
            // An erased witness can be evidence from local hypotheses. Only
            // matching endpoints justify computation during conversion.
            ("#subst", [_, x, y, _, _, _, v, rest @ ..]) if self.same_nf(x, y, depth, fuel) => {
                rest.iter().cloned().fold(v.clone(), Term::app)
            }
            ("#cmp.hasPrefix", [Text(prefix), Text(value)]) => boolean(value.starts_with(prefix)),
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
            ("#row.schemaKeys", [Row(fs)]) => List(fs.keys().cloned().map(Text).collect()),
            ("#row.select", [s, Text(source), Text(target)]) => select_field(s, source, target)?,
            ("#row.copy", [_, Text(source), Text(target), Record(fs)]) => {
                Record(compact::select(fs, source, target))
            }
            ("#row.union", [Row(a), Row(b)]) => Row(compact::overlay(a, b)),
            ("#row.overlay", [_, _, Record(a), Record(b)]) => Record(compact::overlay(a, b)),
            (compact::SUCC, [Nat(n)]) => Nat(n + 1u8),
            (compact::SUCC, [n]) if self.compact_enabled() => {
                call("+", [n.clone(), Nat(1u8.into())])
            }
            (compact::NIL, [_]) => List(vec![]),
            (compact::CONS, [_, v, List(xs)]) => {
                List(std::iter::once(v.clone()).chain(xs.clone()).collect())
            }
            _ => return None,
        })
    }
    // Neither binder's original ID is fresh at the comparison site. In
    // particular zero is an anonymous arrow, never a valid rigid local.
    fn open_both(&self, i: Id, x: &Term, j: Id, y: &Term) -> (Term, Term) {
        let rigid = Local(self.id(), String::new());
        (self.subst(x, i, &rigid), self.subst(y, j, &rigid))
    }

    // For an already typed expression, not a formation check. Only Type,
    // products and aliases (including lets) can inhabit #Kind. #Kind cannot
    // occur as the codomain of an ordinary function, so a stuck application
    // of a type family is small even if its head is now a bare Case. A let
    // still stuck at the budget limit is conservatively treated as large.
    fn large(&self, t: &Term) -> bool {
        match self.nf(t) {
            Const(n) => n == "#Kind" || self.global_type(&n) == Some(&c("#Kind")),
            Local(i, _) => self.let_values.contains_key(&i),
            App(f, _) => matches!(*f, Lam(..)),
            Pi(_, _, _, a, b) => self.large(&a) || self.large(&b),
            _ => false,
        }
    }
    /// Closed conversion never assigns an inference variable while proving a goal.
    fn defeq(&self, a: &Term, b: &Term) -> bool {
        a == b
            || self.same_nf(
                &self.nf(a),
                &self.nf(b),
                0,
                &mut Fuel::new(Reduction::Compute),
            )
    }

    fn compatible(&self, a: &Term, b: &Term) -> bool {
        self.defeq(a, b)
            || (self.has_rewrites()
                && self.same_nf(
                    &self.simplify(a),
                    &self.simplify(b),
                    0,
                    &mut Fuel::new(Reduction::WithLaws),
                ))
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

fn boolean(b: bool) -> Term {
    c(if b { "True" } else { "False" })
}

// A neutral schema or label is not evidence of absence. Skip only known
// distinct labels, and stop at the first shadowing extension.
fn select_field(mut row: &Term, source: &str, target: &str) -> Option<Term> {
    let original = row;
    while let ("#row.union", [rest, Row(patch)]) = row.named() {
        if patch.contains_key(source) {
            return Some(Row(compact::select(patch, source, target)));
        }
        row = rest;
    }
    match row {
        Row(fs) => Some(Row(compact::select(fs, source, target))),
        _ if row != original => Some(call(
            "#row.select",
            [row.clone(), Text(source.into()), Text(target.into())],
        )),
        _ => None,
    }
}
