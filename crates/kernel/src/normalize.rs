use super::*;
use representation::Action;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reduction {
    Compute,
    WithLaws,
}

// A flat list loop can do bounded work per position without spending the
// whole unfolding budget. Only the outermost loop gets this allowance:
// invoking another comparison from a comparator cannot refill it recursively.
struct Fuel {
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

// Only elaboration implements optional resolution, pattern and rewrite hooks.
pub trait Normalize: std::ops::Deref<Target = State> + Sized {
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
}

// No external implementation chooses individual reduction or conversion
// steps. Replay and elaboration share this engine, not the optional hooks.
impl<T: Normalize> Reduce for T {}
trait Reduce: Normalize {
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
        // An inert family or constructor spine is not a reduction step.
        // Its arguments still share the current depth and reduction budget.
        // Do not exempt compact operations that can actually compute.
        let inert = match t {
            Const(n) => !self.defs.contains_key(n) && n != naktam_core::compact::ZERO,
            Local(i, _) => !self.let_values.contains_key(i),
            App(..) => {
                let name = t.named().0;
                self.families.contains_key(name)
                    || self.constructors.contains_key(name)
                        && !matches!(
                            name,
                            naktam_core::compact::CONS
                                | naktam_core::compact::NIL
                                | naktam_core::compact::SUCC
                        )
            }
            _ => false,
        };
        if !inert {
            fuel.steps -= 1;
        }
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
            Const(n) => {
                let cache = match mode {
                    Reduction::Compute => &self.text_lists,
                    Reduction::WithLaws => self.law_cache(),
                };
                if let Some(value) = self.unfold_global(n, cache, next) {
                    return value;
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
                    let pos = rec.scrutinee();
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
                    if let Some(step) = self.logical_step(n, &xs, depth + 1, fuel) {
                        return self.reduce(&step, depth + 1, fuel);
                    }
                    // A comparison callback stays in this pass and mode. It
                    // cannot restart normalization with fresh fuel.
                    match self.representation(n, &xs, |test| {
                        fuel.element(|f| self.reduce(test, depth + 1, f))
                    }) {
                        Action::Value(value) => return value,
                        Action::Step(step) => return self.reduce(&step, depth + 1, fuel),
                        Action::Neutral => (),
                        Action::Unfold(body) => g = body.clone(),
                    }
                }
                if let Some(x) = xs.first() {
                    let step = match &g {
                        Lam(i, _, b) => Some(self.subst(b, *i, x)),
                        Case(_, arms) if self.is_constructor(x) => self.match_pattern(arms, x),
                        _ => None,
                    };
                    if let Some(mut v) = step {
                        // Arguments have already been reduced together. Consume
                        // consecutive lambdas without normalizing the remaining
                        // spine again after every beta step. Charge each step
                        // against the same budget, including on exhaustion.
                        let mut rest = xs.into_iter().skip(1);
                        while let Lam(id, _, body) = &v
                            && fuel.steps > 0
                            && let Some(x) = rest.next()
                        {
                            fuel.steps -= 1;
                            v = self.subst(body, *id, &x);
                        }
                        let applied = rest.fold(v, Term::app);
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
    fn logical_step(&self, op: &str, args: &[Term], depth: usize, fuel: &mut Fuel) -> Option<Term> {
        // Spines are flat. A fold, recursor or projection can return a
        // function; reduce its saturated prefix before applying the rest.
        if let Some(rec) = self.recursors.get(op) {
            let arity = rec.scrutinee() + 1;
            let (prefix, rest) = args.split_at_checked(arity)?;
            let (value, prefix) = prefix.split_last()?;
            let head = self.reduce_recursor(op, rec, prefix, value)?;
            return Some(rest.iter().cloned().fold(head, Term::app));
        }
        match (op, args) {
            // An erased witness can be evidence from local hypotheses. Only
            // matching endpoints justify computation during conversion.
            ("#subst", [_, x, y, _, _, _, v, rest @ ..]) if self.same_nf(x, y, depth, fuel) => {
                Some(rest.iter().cloned().fold(v.clone(), Term::app))
            }
            _ => None,
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fused_beta_keeps_extra_arguments_and_does_not_capture() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.fresh.set(10);
        let first = Local(1, "f".into());
        let second = Local(2, "x".into());
        let app = lambdas(
            [first.clone(), second.clone()].into_iter(),
            first.app(second.clone()),
        )
        .app(second.clone())
        .app(Nat(7u8.into()))
        .app(Nat(9u8.into()));
        let expected = second.app(Nat(7u8.into())).app(Nat(9u8.into()));
        assert_eq!(env.nf(&app), expected);
        // Exhausting the budget may suspend normalization but cannot drop
        // any arguments. Normalizing that residual gives the same result.
        for steps in 0..8 {
            let mut fuel = Fuel::new(Reduction::Compute);
            fuel.steps = steps;
            let residual = env.reduce(&app, 0, &mut fuel);
            assert_eq!(env.nf(&residual), expected);
        }
    }

    #[test]
    fn comparison_budget_is_local_and_cannot_nest() {
        let mut fuel = Fuel::new(Reduction::WithLaws);
        fuel.steps = 3;
        fuel.element(|outer| {
            assert!(outer.mode == Reduction::WithLaws);
            assert_eq!(outer.steps, 35);
            outer.steps = 1;
            outer.element(|inner| {
                assert_eq!(inner.steps, 1);
                inner.steps = 0;
            });
        });
        assert_eq!(fuel.steps, 0);
    }
}
