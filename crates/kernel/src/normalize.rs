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

// Opening a binder substitutes one fresh local. Test its ID first: scanning
// every remaining let body would be quadratic. For compound replacements,
// check the body first so an absent target never scans a large argument.
fn captures(i: Id, body: &Term, id: Id, value: &Term) -> bool {
    match value {
        // These leaves contain no locals. Repeatedly looking for the target
        // in every remaining product would rescan the entire telescope.
        Const(_) | Nat(_) | Text(_) | Meta(_) | Certificate(_) => false,
        Local(j, _) => i == *j && body.free(id),
        _ => {
            #[cfg(feature = "test-support")]
            testing::capture_check(body, id, value, i);
            body.free(id) && {
                #[cfg(test)]
                tests::VALUE_SCANS.set(tests::VALUE_SCANS.get() + 1);
                value.free(i)
            }
        }
    }
}

// Prove that mapping this application would reproduce it exactly. Even
// an absent local isn't enough on its own: map_children collapses empty
// spines and flattens nested heads. Bound speculative work on deep chains.
fn unaffected_by_subst(t: &Term, id: Id) -> bool {
    #[cfg(feature = "test-support")]
    if testing::copying_substitution() {
        return false;
    }
    fn visit(t: &Term, id: Id, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Local(i, _) => *i != id,
            App(f, xs) => {
                !xs.is_empty()
                    && !matches!(**f, App(..))
                    && visit(f, id, left)
                    && xs.iter().all(|x| visit(x, id, left))
            }
            Lam(_, _, body) => visit(body, id, left),
            Pi(_, _, _, a, b) | Ann(a, b) => visit(a, id, left) && visit(b, id, left),
            List(xs) => xs.iter().all(|x| visit(x, id, left)),
            Case(_, arms) => arms.iter().all(|(_, body)| visit(body, id, left)),
            Const(_) | Nat(_) | Text(_) | Meta(_) | Certificate(_) => true,
        }
    }
    let mut remaining = 128;
    visit(t, id, &mut remaining)
}

// The caller is about to discard the entire old tree. Reuse its storage on
// straight-line paths. Delegate renaming and spine reconstruction to subst,
// including malformed spines (map_children also collapses empty applications).
pub(super) fn subst_owned(env: &impl Normalize, mut t: Term, id: Id, value: &Term) -> Term {
    #[cfg(feature = "test-support")]
    let _clock = testing::Clock::work(testing::WorkKind::Substitution);
    fn visit(env: &impl Normalize, t: &mut Term, id: Id, value: &Term) {
        #[cfg(feature = "test-support")]
        testing::substitution_node(matches!(t, Local(i, _) if *i == id));
        match t {
            Local(i, _) if *i == id => *t = value.clone(),
            Lam(i, _, body) | Pi(_, i, _, _, body) => {
                if *i != id {
                    if *i != 0 && captures(*i, body, id, value) {
                        #[cfg(feature = "test-support")]
                        testing::substitution_fallback();
                        *t = env.subst(t, id, value);
                        return;
                    }
                    visit(env, body, id, value);
                }
                // Match subst's fresh-ID order: range before domain. A
                // shadowing binder still doesn't scope over its domain.
                if let Pi(_, _, _, domain, _) = t {
                    visit(env, domain, id, value);
                }
            }
            App(..) if unaffected_by_subst(t, id) => (),
            App(head, args) => {
                if args.is_empty()
                    || matches!(**head, App(..))
                    || (matches!(**head, Local(i, _) if i == id) && matches!(value, App(..)))
                {
                    #[cfg(feature = "test-support")]
                    testing::substitution_fallback();
                    *t = env.subst(t, id, value);
                    return;
                }
                visit(env, head, id, value);
                for arg in args {
                    visit(env, arg, id, value);
                }
            }
            Ann(x, ty) => {
                visit(env, x, id, value);
                visit(env, ty, id, value);
            }
            List(xs) => xs.iter_mut().for_each(|x| visit(env, x, id, value)),
            Case(_, arms) => arms.iter_mut().for_each(|(_, x)| visit(env, x, id, value)),
            Local(..) | Const(_) | Meta(_) | Certificate(_) | Text(_) | Nat(_) => (),
        }
    }
    if id != 0 {
        #[cfg(feature = "test-support")]
        let expected = testing::reference_subst(env.fresh.get(), &t, id, value);
        visit(env, &mut t, id, value);
        #[cfg(feature = "test-support")]
        if let Some((reference, fresh)) = expected {
            assert_eq!(t, reference);
            assert_eq!(env.fresh.get(), fresh);
        }
    }
    t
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
            } else if i != 0 && captures(i, body, id, value) {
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
            App(..) if unaffected_by_subst(t, id) => t.clone(),
            _ => t.map_children(|x| self.subst(x, id, value)),
        }
    }

    fn zonk(&self, t: &Term) -> Term {
        if let Meta(i) = t
            && let Some(v) = self.solution(i)
        {
            return self.zonk(v);
        }
        // A block is a chain of immediate lambda applications. A meta at
        // the end would make a pre-scan revisit every remaining suffix.
        // Mapping either node is an exact clone when there are no metas:
        // the head is a lambda, never another application to flatten.
        let binder = matches!(t, Lam(..)) || matches!(t.split(), (Lam(..), [_]));
        if !binder && !t.metas() {
            return t.clone();
        }
        t.map_children(|x| self.zonk(x))
    }
    fn nf(&self, t: &Term) -> Term {
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::nf(t);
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

// A representation step hands us an owned term. On a flat literal list
// reduce would charge the list root, then clone each inert element. Move
// the completed term instead. Exhaustion and nonliteral elements still take
// the ordinary path, with the original mode, depth and shared fuel.
fn finish_step(env: &impl Normalize, step: Term, depth: usize, fuel: &mut Fuel) -> Term {
    #[cfg(feature = "test-support")]
    if testing::copying_lists() {
        let _built = testing::demand::constructed(&step);
        return env.reduce(&step, depth, fuel);
    }
    if let List(items) = &step
        && depth < 96
        && fuel.steps > 0
        && items.iter().all(|x| matches!(x, Nat(_) | Text(_)))
    {
        fuel.steps -= 1;
        #[cfg(feature = "test-support")]
        testing::demand::reused(items.len());
        return step;
    }
    #[cfg(feature = "test-support")]
    let _built = testing::demand::constructed(&step);
    env.reduce(&step, depth, fuel)
}

// No external implementation chooses individual reduction or conversion
// steps. Replay and elaboration share this engine, not the optional hooks.
impl<T: Normalize> Reduce for T {}
trait Reduce: Normalize {
    // Compute only on canonical inputs. A stuck eliminator is neutral, never a proof.
    fn reduce(&self, t: &Term, depth: usize, fuel: &mut Fuel) -> Term {
        #[cfg(feature = "test-support")]
        testing::demand::visit();
        // Atomic literals cannot reduce or contain metas. Traversing a flat
        // literal list should not consume the budget for its enclosing call.
        if matches!(t, Nat(_) | Text(_)) {
            return t.clone();
        }
        // A suspended lambda does not compute. Beta is charged at the
        // application, and comparison opens both bodies at one rigid local.
        if depth >= 96 || fuel.steps == 0 || matches!(t, Lam(..)) {
            return self.zonk(t);
        }
        #[cfg(feature = "test-support")]
        if let List(xs) = t {
            testing::demand::list(t, xs);
        }
        // Select a handler before forcing the others. A neutral eliminator
        // is not a step: charge the selection only when it can actually
        // fire. All the arguments still share the caller's budget.
        if let App(f, args) = t
            && let Const(n) = &**f
            && let Some(rec) = self.lookup_recursor(n)
            && rec.kind != Elimination::Fold
            && let pos = rec.scrutinee()
            && let Some(scrutinee) = args.get(pos)
        {
            let value = self.reduce(scrutinee, depth + 1, fuel);
            if fuel.steps > 0
                && let Some(head) = self.reduce_recursor(n, rec, &args[..pos], &value)
            {
                fuel.steps -= 1;
                let step = args[pos + 1..].iter().cloned().fold(head, Term::app);
                return self.reduce(&step, depth + 1, fuel);
            }
            let mut next = |x: &Term| self.reduce(x, depth + 1, fuel);
            let mut xs: Vec<_> = args[..pos].iter().map(&mut next).collect();
            xs.push(value);
            xs.extend(args[pos + 1..].iter().map(next));
            return App(f.clone(), xs.into());
        }
        // Products, families and constructors have no head step. Their
        // children still share the current depth and reduction budget.
        // Do not exempt compact operations that can actually compute.
        let inert = match t {
            Pi(..) => true,
            Const(n) => {
                session::observe(n);
                !self.defs.contains_key(n) && n != naktam_core::compact::ZERO
            }
            Local(i, _) => !self.let_values.contains_key(i),
            App(..) => {
                let name = t.named().0;
                session::observe(name);
                self.families.contains_key(name)
                    || self.lookup_constructor(name).is_some()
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
            App(f, args) => {
                // Inspect a visible lambda prefix without spending fuel on
                // the head before its arguments. A solved meta could reveal
                // a use, so predict nothing for a body containing metas.
                let mut head = match &**f {
                    Const(n) => self.transparent_body(n).unwrap_or(f),
                    Local(i, _) => self.let_values.get(i).unwrap_or(f),
                    Ann(term, _) => term.as_ref(),
                    _ => f.as_ref(),
                };
                #[cfg(feature = "test-support")]
                if mode == Reduction::Compute
                    && let Some(list) = testing::batch_list(self, t, head, depth, &mut fuel.steps)
                {
                    return list;
                }
                #[cfg(feature = "test-support")]
                let mut pending = args.len();
                #[cfg(feature = "test-support")]
                let mut next = |x: &Term| self.reduce(x, depth + 1, fuel);
                let mut xs: Vec<_> = args
                    .iter()
                    .map(|x| {
                        #[cfg(feature = "test-support")]
                        let _argument = {
                            pending -= 1;
                            testing::demand::argument(head, pending)
                        };
                        if let Lam(id, _, body) = head {
                            head = body;
                            if !matches!(x, Nat(_) | Text(_) | Lam(..))
                                && !body.free(*id)
                                && !body.metas()
                            {
                                // Keep the real argument for substitution or
                                // a residual, not an erased placeholder.
                                #[cfg(feature = "test-support")]
                                testing::demand::skipped();
                                return self.zonk(x);
                            }
                        }
                        next(x)
                    })
                    .collect();
                let mut g = next(f);
                if let App(h, mut prev) = g {
                    prev.append(&mut xs);
                    xs = prev.into_vec();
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
                    match self.representation(n, &mut xs, |test| {
                        fuel.element(|f| self.reduce(test, depth + 1, f))
                    }) {
                        Action::Value(value) => return value,
                        Action::Step(step) => return finish_step(self, step, depth + 1, fuel),
                        Action::Neutral => (),
                        Action::Unfold(body) => g = body.clone(),
                    }
                }
                if let Some(x) = xs.first() {
                    #[cfg(feature = "test-support")]
                    let forwarded = testing::demand::forwarded(&g, &xs, args.len());
                    #[cfg(feature = "test-support")]
                    if let Lam(i, _, body) = &g {
                        testing::demand::beta(*i, body, xs.len() - 1);
                    }
                    let mut v = match g {
                        Lam(i, _, b) => subst_owned(self, *b, i, x),
                        Case(_, ref arms)
                            if self.is_constructor(x)
                                && let Some(step) = self.match_pattern(arms, x) =>
                        {
                            step
                        }
                        // Unfolding a definition can expose a partial
                        // application. Otherwise the spine is already flat.
                        App(..) => return xs.into_iter().fold(g, Term::app),
                        _ => return App(Box::new(g), xs.into()),
                    };
                    // Arguments have already been visited together. Consume
                    // consecutive lambdas without normalizing the remaining
                    // spine again after every beta step. Charge each step
                    // against the same budget, including on exhaustion.
                    let mut rest = xs.into_iter().skip(1);
                    while fuel.steps > 0
                        && rest.len() > 0
                        && let Lam(id, _, body) = v
                    {
                        fuel.steps -= 1;
                        #[cfg(feature = "test-support")]
                        testing::demand::beta(id, &body, rest.len() - 1);
                        v = subst_owned(self, *body, id, &rest.next().unwrap());
                    }
                    let applied = rest.fold(v, Term::app);
                    #[cfg(feature = "test-support")]
                    let _scope = testing::demand::applied(&applied, forwarded);
                    return self.reduce(&applied, depth + 1, fuel);
                }
                return g;
            }
            Case(..) => return self.zonk(t),
            _ => return t.map_children(next),
        }
        t.clone()
    }
    fn logical_step(&self, op: &str, args: &[Term], depth: usize, fuel: &mut Fuel) -> Option<Term> {
        // Spines are flat. A fold, recursor or projection can return a
        // function; reduce its saturated prefix before applying the rest.
        if let Some(rec) = self.lookup_recursor(op) {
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
        #[cfg(feature = "test-support")]
        let _clock = {
            testing::Clock::comparison_call();
            testing::Clock::comparison()
        };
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
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitution_retains_shared_unaffected_arguments() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let target = Local(1, "target".into());
        let payload = call("many", (0..32).map(|i| c(&format!("unchanged{i}"))));
        let term = call("pair", [target, payload]);
        let ptr = |t: &Term| t.split().1[1].split().1.as_ptr();
        let original = ptr(&term);
        let expected = env.subst(&term, 1, &c("replacement"));
        let actual = subst_owned(&env, term.clone(), 1, &c("replacement"));
        assert_eq!(expected, actual);
        assert_eq!(expected.split().1[0], c("replacement"));
        assert_eq!(ptr(&expected), original);
        assert_eq!(ptr(&actual), original);
        assert_eq!(env.fresh.get(), 0);
    }

    #[test]
    fn substitution_falls_back_on_late_uses_and_nested_malformed_spines() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let local = Local(1, "target".into());
        let outside = Local(2, "outside".into());
        let shadow = Lam(2, "y".into(), Box::new(local.clone()));
        let late = |x| call("many", (0..200).map(|_| c("unused")).chain([x]));
        let term = late(shadow);
        let expected = late(Lam(101, "y".into(), Box::new(outside.clone())));
        env.fresh.set(100);
        assert_eq!(env.subst(&term, 1, &outside), expected);
        assert_eq!(env.fresh.replace(100), 101);
        assert_eq!(subst_owned(&env, term, 1, &outside), expected);
        assert_eq!(env.fresh.get(), 101);

        // Even without a matching local, substitution must still do
        // map_children's collapse/flatten below a list and annotation.
        let nested = App(Box::new(c("a").app(c("b"))), vec![c("c")].into());
        let empty = App(Box::new(c("ty")), vec![].into());
        let wrap = |x: Term, ty| c("f").app(List(vec![x.annotated(ty)]));
        let malformed = wrap(nested, empty);
        let expected = wrap(call("a", [c("b"), c("c")]), c("ty"));
        assert_eq!(env.subst(&malformed, 1, &outside), expected);
        assert_eq!(subst_owned(&env, malformed, 1, &outside), expected);
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn sparse_substitution_agrees_with_copying_at_budget_boundaries() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let payload = c("p").app(c("q"));
        let body = call("f", [Local(1, "x".into()), payload.clone(), payload]);
        let redex = Lam(1, "x".into(), Box::new(body)).app(c("g").app(c("v")));
        for mode in [Reduction::Compute, Reduction::WithLaws] {
            for depth in [0, 94, 95, 96] {
                for steps in 0..12 {
                    let run = || {
                        env.fresh.set(100);
                        let mut fuel = Fuel::new(mode);
                        fuel.steps = steps;
                        let result = env.reduce(&redex, depth, &mut fuel);
                        (result, fuel.steps, env.fresh.get())
                    };
                    assert_eq!(run(), testing::with_copying_substitution(run));
                }
            }
        }
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn batching_preserves_residuals_budget_and_body_reads() {
        use naktam_core::compact::CONS;
        use testing::{body_reads, demand::measure, header, with_batched_lists};
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let wrapper = |id| Lam(1, "a".into(), Box::new(c(CONS).app(Local(id, "a".into()))));
        env.state.defs.insert("alias".into(), wrapper(1));
        let chain = |op: &str, ty: Term, x: Term, tail: Term| {
            (0..2).fold(tail, |rest, _| call(op, [ty.clone(), x.clone(), rest]))
        };
        let check = |env: &Environment, t: &Term, mode, depth, steps, batches| {
            let run = || {
                let mut fuel = Fuel::new(mode);
                fuel.steps = steps;
                let mut result = None;
                let reads = body_reads(|| {
                    let _header = header();
                    result = Some(env.reduce(t, depth, &mut fuel));
                });
                (result, fuel.steps, reads)
            };
            let expected = run();
            let (actual, [counts, ..]) = with_batched_lists(|| measure(run));
            assert_eq!(actual, expected, "depth={depth} steps={steps}");
            assert_eq!(counts.batches, batches, "depth={depth} steps={steps}");
        };
        let x = || Nat(1u8.into());
        let tail = || List(vec![Nat(2u8.into()), Nat(3u8.into())]);
        for (op, extra_depth, cost) in [(CONS, 0, 5), ("alias", 1, 11)] {
            let term = chain(op, c("Nat"), x(), tail());
            for mode in [Reduction::Compute, Reduction::WithLaws] {
                for depth in [0, 92, 93, 94, 95, 96] {
                    for steps in 0..=13 {
                        let eligible = mode == Reduction::Compute
                            && depth + 2 + extra_depth < 96
                            && steps >= cost;
                        check(&env, &term, mode, depth, steps, usize::from(eligible));
                    }
                }
            }
        }
        let term = chain("alias", c("Nat"), x(), tail());
        for t in [
            chain("alias", c("Nat"), c("open"), tail()),
            chain("alias", c("Nat"), x(), List(vec![Meta(1)])),
            chain("alias", c("Nat"), x(), Local(1, "xs".into())),
            chain("alias", c("alias"), x(), tail()),
            call("alias", [c("Nat"), x()]),
        ] {
            check(&env, &t, Reduction::Compute, 0, 30, 0);
        }
        env.state.defs.insert("alias".into(), wrapper(2));
        check(&env, &term, Reduction::Compute, 0, 30, 0);
        env.state.defs.insert("alias".into(), wrapper(1));
        env.state.host_layouts.insert(CONS.into(), vec![]);
        check(&env, &term, Reduction::Compute, 0, 30, 0);
        env.state.host_layouts.clear();
        env.state.defs.insert(CONS.into(), c("different"));
        check(&env, &term, Reduction::Compute, 0, 30, 0);
    }

    #[test]
    fn moving_a_constructed_list_matches_reduction_at_the_budget_edges() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state
            .defs
            .insert("open".into(), Text("resolved".into()));
        for items in [
            vec![],
            vec![Text("first".into()), Text("second".into())],
            vec![Nat(1u8.into()), Nat(2u8.into())],
            vec![Text("x".into()), c("open"), c("open")],
            vec![List(vec![c("open")])],
        ] {
            let t = List(items);
            for mode in [Reduction::Compute, Reduction::WithLaws] {
                for depth in [0, 95, 96] {
                    for steps in 0..=4 {
                        let mut before = Fuel::new(mode);
                        before.steps = steps;
                        let mut after = Fuel::new(mode);
                        after.steps = steps;
                        let expected = env.reduce(&t, depth, &mut before);
                        assert_eq!(finish_step(&env, t.clone(), depth, &mut after), expected);
                        assert_eq!(after.steps, before.steps);
                    }
                }
            }
        }
    }

    #[test]
    fn cons_only_takes_saturated_arguments_and_keeps_both_payloads() {
        use naktam_core::compact::CONS;
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let head = String::from("head");
        let tail = String::from("original tail");
        let allocations = (head.as_ptr(), tail.as_ptr());
        let mut args = vec![c("Text"), Text(head), List(vec![Text(tail)])];
        let original = args.clone();
        for len in 0..3 {
            assert!(matches!(
                env.representation(CONS, &mut args[..len], |_| unreachable!()),
                Action::Neutral
            ));
            assert_eq!(args, original);
        }
        args.push(c("extra"));
        assert!(matches!(
            env.representation(CONS, &mut args, |_| unreachable!()),
            Action::Neutral
        ));
        assert_eq!(args.pop(), Some(c("extra")));
        assert_eq!(args, original);
        let Action::Step(step) = env.representation(CONS, &mut args, |_| unreachable!()) else {
            panic!()
        };
        let result = finish_step(&env, step, 1, &mut Fuel::new(Reduction::Compute));
        let List(items) = result else { panic!() };
        let [Text(h), Text(t)] = &items[..] else {
            panic!()
        };
        assert_eq!((h.as_str(), t.as_str()), ("head", "original tail"));
        assert_eq!((h.as_ptr(), t.as_ptr()), allocations);
    }

    #[test]
    fn atomic_replacements_preserve_binders_but_an_open_local_still_renames() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.fresh.set(100);
        let body = Local(1, "x".into());
        let under = |id, t| Lam(id, "inner".into(), Box::new(t));
        for value in [
            c("inner"),
            Nat(2u8.into()),
            Text("inner".into()),
            Meta(2),
            Certificate(2),
        ] {
            let expected = under(2, value.clone());
            let term = under(2, body.clone());
            assert_eq!(env.subst(&term, 1, &value), expected);
            assert_eq!(subst_owned(&env, term, 1, &value), expected);
            assert_eq!(env.fresh.get(), 100);
        }
        let open = Local(2, "inner".into());
        assert_eq!(
            subst_owned(&env, under(2, body), 1, &open),
            under(101, open)
        );
        assert_eq!(env.fresh.get(), 101);
    }

    #[test]
    fn owned_substitution_matches_borrowed_even_on_shadowing_and_nonflat_spines() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let target = Local(1, "target".into());
        let capture = Lam(2, "inner".into(), Box::new(target.clone()));
        let pi = |i, a, b| Pi(Mode::Explicit, i, "binder".into(), Box::new(a), Box::new(b));
        let terms = [
            pi(1, target.clone(), target.clone()),
            pi(3, capture.clone(), capture.clone()),
            Lam(1, "shadow".into(), Box::new(target.clone())),
            List(vec![
                target.clone().annotated(capture),
                Meta(4),
                Certificate(5),
            ]),
            target.clone().app(c("argument")),
            App(Box::new(target.clone()), vec![].into()),
            App(
                Box::new(target.clone().app(c("a"))),
                vec![target.clone()].into(),
            ),
        ];
        for value in [
            Local(2, "outside".into()),
            c("f").app(Local(2, "outside".into())),
            target,
        ] {
            for term in &terms {
                for id in [0, 1, 2, 99] {
                    env.fresh.set(100);
                    let expected = env.subst(term, id, &value);
                    let fresh = env.fresh.replace(100);
                    assert_eq!(subst_owned(&env, term.clone(), id, &value), expected);
                    assert_eq!(env.fresh.get(), fresh);
                }
            }
        }
    }

    thread_local! {
        pub(super) static VALUE_SCANS: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn compound_capture_scans_the_argument_only_at_a_live_binder() {
        // Count actual predicate evaluations, not the profiler's estimate.
        // Testing only the resulting term/fresh ID would miss an eager scan.
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let value = List(vec![c("unused"); 4096]);
        let under = |body| {
            Pi(
                Mode::Explicit,
                2,
                "y".into(),
                Box::new(c("Nat")),
                Box::new(body),
            )
        };
        for (body, expected) in [(c("Nat"), 0), (Local(1, "x".into()), 1)] {
            let term = under(body);
            VALUE_SCANS.set(0);
            let borrowed = env.subst(&term, 1, &value);
            assert_eq!(VALUE_SCANS.replace(0), expected);
            assert_eq!(subst_owned(&env, term, 1, &value), borrowed);
            assert_eq!(VALUE_SCANS.replace(0), expected);
        }
    }

    #[test]
    fn substitution_skips_capture_checks_when_the_target_is_absent() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.fresh.set(100);
        // The replacement contains the binder ID, but there is no insertion
        // under that binder. It must remain unchanged without a fresh ID.
        let value = List(vec![Local(2, "outside".into()); 4096]);
        let untouched = Lam(2, "inside".into(), Box::new(c("Nat")));
        assert_eq!(env.subst(&untouched, 1, &value), untouched);
        assert_eq!(env.state.fresh.get(), 100);

        // A Pi binder shadows only its range. Its domain still receives the
        // replacement, even when the range does not contain the target.
        let term = Pi(
            naktam_core::Mode::Explicit,
            2,
            "inside".into(),
            Box::new(Local(1, "target".into())),
            Box::new(c("Nat")),
        );
        let expected = Pi(
            naktam_core::Mode::Explicit,
            2,
            "inside".into(),
            Box::new(value.clone()),
            Box::new(c("Nat")),
        );
        assert_eq!(env.subst(&term, 1, &value), expected);
        assert_eq!(env.state.fresh.get(), 100);
    }

    #[test]
    fn substitution_still_renames_capturing_binders_and_respects_shadowing() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.fresh.set(100);
        let value = Local(2, "outside".into());
        let body = Local(1, "target".into()).app(Local(2, "inside".into()));
        let term = Lam(2, "inside".into(), Box::new(body));
        let expected = Lam(
            101,
            "inside".into(),
            Box::new(value.clone().app(Local(101, "inside".into()))),
        );
        assert_eq!(env.subst(&term, 1, &value), expected);
        assert_eq!(env.state.fresh.get(), 101);
        let shadowed = Lam(1, "target".into(), Box::new(Local(1, "target".into())));
        assert_eq!(env.subst(&shadowed, 1, &value), shadowed);
        assert_eq!(env.state.fresh.get(), 101);

        // A shadowing Pi also permits substitution into its domain.
        let shadowed = Pi(
            naktam_core::Mode::Explicit,
            1,
            "target".into(),
            Box::new(Local(1, "target".into())),
            Box::new(Local(1, "target".into())),
        );
        let expected = Pi(
            naktam_core::Mode::Explicit,
            1,
            "target".into(),
            Box::new(value.clone()),
            Box::new(Local(1, "target".into())),
        );
        assert_eq!(env.subst(&shadowed, 1, &value), expected);
        assert_eq!(env.state.fresh.get(), 101);
    }

    #[test]
    fn product_children_share_one_budget() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.defs.insert("Alias".into(), c("Nat"));
        let ty = arrow(c("Alias"), c("Alias"));
        let mut fuel = Fuel::new(Reduction::Compute);
        fuel.steps = 1;
        let partial = env.reduce(&ty, 0, &mut fuel);
        assert_eq!(partial, arrow(c("Nat"), c("Alias")));
        assert_eq!(fuel.steps, 0);
        assert_eq!(env.nf(&partial), arrow(c("Nat"), c("Nat")));
    }

    #[test]
    fn neutral_elimination_preserves_the_budget_but_selection_spends_it() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.fresh.set(10);
        env.state
            .constructors
            .insert("Pack".into(), vec![Slot::Plain]);
        env.state.recursors.insert(
            "recBox".into(),
            Recursor {
                branches: vec![("Pack".into(), vec![])],
                implicit: 1,
                indices: 0,
                kind: Elimination::Rec,
            },
        );
        let x = Local(1, "x".into());
        let motive = Lam(2, "box".into(), Box::new(arrow(c("Nat"), c("Nat"))));
        let select = |id| {
            Lam(
                3,
                "a".into(),
                Box::new(Lam(4, "b".into(), Box::new(Local(id, String::new())))),
            )
        };
        let project = |id, value, arg| call("recBox", [motive.clone(), select(id), value, arg]);
        let extra = Nat(9u8.into());
        let open = project(3, x.clone(), extra.clone());
        let mut fuel = Fuel::new(Reduction::Compute);
        fuel.steps = 1;
        assert_eq!(env.reduce(&open, 0, &mut fuel), open);
        assert_eq!(fuel.steps, 1);
        assert!(!env.defeq(&open, &project(4, x.clone(), extra.clone())));

        // Even a stuck spine reduces its children against the shared budget.
        let redex = Lam(5, "n".into(), Box::new(Local(5, "n".into()))).app(extra.clone());
        assert_eq!(env.reduce(&project(3, x, redex), 0, &mut fuel), open);
        assert_eq!(fuel.steps, 0);

        // Let unfolding, selection and application consume separate steps.
        // Exhaustion at either boundary retains the complete remaining spine.
        let field = Nat(7u8.into());
        let packed = c("Pack").app(field.clone());
        env.state.let_values.insert(1, packed.clone());
        let mut term = open;
        for expected in [
            project(3, packed, extra.clone()),
            Lam(4, "b".into(), Box::new(field.clone())).app(extra),
            field,
        ] {
            fuel.steps = 1;
            term = env.reduce(&term, 0, &mut fuel);
            assert_eq!(term, expected);
            assert_eq!(fuel.steps, 0);
        }
    }

    #[test]
    fn discarded_arguments_do_not_spend_the_selected_arguments_budget() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.fresh.set(10);
        // Unfolding a constant whose body is another global would leave
        // evidence in the literal cache even if the final answer were right.
        env.state.defs.insert("unused".into(), c("names"));
        env.state
            .defs
            .insert("names".into(), List(vec![Text("a".into())]));
        env.state.defs.insert("answer".into(), Nat(4u8.into()));
        let selected = Local(2, "selected".into());
        let project = lambdas(
            [
                Local(1, "before".into()),
                selected.clone(),
                Local(3, "after".into()),
            ]
            .into_iter(),
            selected,
        );
        env.state.defs.insert("project".into(), project);
        let term = call("project", [c("unused"), c("answer"), c("unused")]);
        // Application, project, answer and two more beta steps. Partial
        // results retain even the uncomputed arguments until consumed.
        for steps in 0..=5 {
            let mut fuel = Fuel::new(Reduction::Compute);
            fuel.steps = steps;
            let result = env.reduce(&term, 0, &mut fuel);
            if steps == 4 {
                assert!(matches!(result.split(), (Lam(3, ..), [Const(n)]) if n == "unused"));
            }
            assert_eq!(result == Nat(4u8.into()), steps == 5);
            assert_eq!(env.nf(&result), Nat(4u8.into()));
            assert!(env.text_lists.borrow().is_empty());
        }
        assert_eq!(env.nf(&c("unused")), List(vec![Text("a".into())]));
        assert!(env.text_lists.borrow().contains_key("unused"));
    }

    #[test]
    fn used_arguments_still_reduce_before_unfolding_the_head() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.state.defs.insert(
            "take".into(),
            Lam(1, "x".into(), Box::new(Local(1, "x".into()))),
        );
        env.state.defs.insert("answer".into(), Nat(4u8.into()));
        let mut fuel = Fuel::new(Reduction::Compute);
        fuel.steps = 2;
        let term = c("take").app(c("answer"));
        // Application and argument consume both steps. Unfolding take
        // first would instead leave its operand unreduced.
        assert_eq!(
            env.reduce(&term, 0, &mut fuel),
            c("take").app(Nat(4u8.into()))
        );
        assert_eq!(fuel.steps, 0);
    }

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
