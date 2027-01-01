use super::*;
use representation::Action;
use std::{borrow::Cow, sync::Arc};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reduction {
    Compute,
    WithLaws,
}

const DEPTH_LIMIT: usize = 96;

// A flat list loop can do bounded work per position without spending the
// whole unfolding budget. Only the outermost loop gets this allowance:
// invoking another comparison from a comparator cannot refill it recursively.
struct Fuel {
    mode: Reduction,
    steps: usize,
    in_loop: bool,
    // Maximum absolute depth in the current candidate, or at least
    // DEPTH_LIMIT when its trace cannot be replayed with ordinary fuel.
    peak: usize,
    demands: Table,
    scoped: bool,
}
impl Fuel {
    fn new(mode: Reduction) -> Self {
        Self {
            mode,
            steps: 4096,
            in_loop: false,
            peak: 0,
            demands: Vec::new(),
            scoped: false,
        }
    }

    fn element<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.in_loop {
            return f(self);
        }
        // A comparator has a different slack rule. Never save an enclosing trace.
        self.peak = DEPTH_LIMIT;
        let mut local = Self {
            mode: self.mode,
            steps: self.steps + 32,
            in_loop: true,
            peak: DEPTH_LIMIT,
            demands: Vec::new(),
            scoped: false,
        };
        let result = f(&mut local);
        self.steps = self.steps.min(local.steps);
        result
    }
}

type Table = Vec<[Option<Demand>; 2]>;

/// Scratch storage for a fixed declaration context, not a typing judgment.
/// Only use while global meanings, solutions, layouts and laws are fixed.
/// Snapshots deliberately omit this field. See docs/DECLARATION-DEMANDS.md.
#[derive(Default)]
pub struct Reductions {
    compute: Cell<Table>,
    laws: Cell<Table>,
}

fn normalize(env: &impl Normalize, t: &Term, mode: Reduction) -> Term {
    let mut fuel = Fuel::new(mode);
    let Some(scope) = &env.header_reductions else {
        return env.reduce(t, 0, &mut fuel);
    };
    #[cfg(feature = "test-support")]
    if testing::call_local() {
        return env.reduce(t, 0, &mut fuel);
    }
    // Every local substitution change resets the scope. A populated
    // manifest cache still forces the previous call-local path.
    if !empty_caches(env, mode) {
        return env.reduce(t, 0, &mut fuel);
    }
    let table = match mode {
        Reduction::Compute => &scope.compute,
        Reduction::WithLaws => &scope.laws,
    };
    // A nested nf, e.g. to inspect a constructor telescope, gets its own
    // budget and an empty table. Its entries need not survive this call.
    fuel.scoped = true;
    fuel.demands = table.take();
    let result = env.reduce(t, 0, &mut fuel);
    table.set(fuel.demands);
    result
}

struct Demand {
    input: Term,
    result: Term,
    cost: usize,
    height: usize,
}

const SLOTS: usize = 64;

fn slot(name: &str, args: &[Term]) -> usize {
    // Cheap bucket selection only. Equality below checks the *whole* input.
    fn tag(n: &str) -> usize {
        (n.len() % SLOTS) * 17 + usize::from(n.as_bytes().last().copied().unwrap_or(0))
    }
    fn head(t: &Term) -> usize {
        match t.split().0 {
            Const(n) => tag(n),
            Local(i, _) => *i as usize % SLOTS,
            _ => 0,
        }
    }
    // A family of projections can have identical outer heads and arities
    // but differ at the end of a nested argument. Sample only a bounded
    // path, even on noncanonical inputs. No lookup or normalization here.
    fn tail(mut t: &Term) -> usize {
        let mut key = head(t);
        for _ in 0..4 {
            let Some(arg) = t.split().1.last() else { break };
            key = (key * 11 + head(arg)) % SLOTS;
            t = arg;
        }
        key
    }
    (tag(name) * 7
        + (args.len() % SLOTS) * 13
        + args.first().map_or(0, head) * 5
        + args.last().map_or(0, tail))
        % SLOTS
}

fn empty_caches(env: &impl Normalize, mode: Reduction) -> bool {
    env.text_lists.borrow().is_empty()
        && (mode == Reduction::Compute || env.law_cache().borrow().is_empty())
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

// Cover the arguments only. The head still needs ordinary substitution
// and may itself expose a partial application.
fn unchanged_args(args: &naktam_core::term::Spine<Term>, id: Id) -> bool {
    #[cfg(feature = "test-support")]
    if testing::copying_substitution() {
        return false;
    }
    args.unchanged_by_subst(id)
}

// These leaf heads are fixed by this substitution. This says nothing
// about the arguments, or about whether the head can reduce.
fn fixed_head(head: &Term, id: Id) -> bool {
    #[cfg(feature = "test-support")]
    if testing::copying_substitution() {
        return false;
    }
    matches!(head, Const(_)) || matches!(head, Local(i, _) if *i != id)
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
                if !fixed_head(head, id) {
                    visit(env, Arc::make_mut(head), id, value);
                }
                if unchanged_args(args, id) {
                    return;
                }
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
            App(f, xs) if !xs.is_empty() && fixed_head(f, id) => {
                if unchanged_args(xs, id) {
                    t.clone()
                } else {
                    App(
                        f.clone(),
                        xs.iter().map(|x| self.subst(x, id, value)).collect(),
                    )
                }
            }
            App(f, xs) if !xs.is_empty() && unchanged_args(xs, id) => {
                match self.subst(f, id, value) {
                    App(h, mut prefix) => {
                        prefix.extend(xs.iter().cloned());
                        App(h, prefix)
                    }
                    head => App(Arc::new(head), xs.clone()),
                }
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
        normalize(self, t, Reduction::Compute)
    }

    // Explicit compatibility operation. No checked equations enter ordinary
    // reduction, including computations beneath binders or inside callbacks.
    fn simplify(&self, t: &Term) -> Term {
        if !self.has_rewrites() {
            return self.nf(t);
        }
        normalize(self, t, Reduction::WithLaws)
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
        && depth < DEPTH_LIMIT
        && fuel.steps > 0
        && items.iter().all(|x| matches!(x, Nat(_) | Text(_)))
    {
        fuel.peak = fuel.peak.max(depth);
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
        fuel.peak = fuel.peak.max(depth);
        if let App(f, args) = t
            && let Const(name) = &**f
            && !fuel.in_loop
            && fuel.steps > 2
            && depth < DEPTH_LIMIT
            && (depth != 0 || fuel.scoped)
            && empty_caches(self, fuel.mode)
        {
            #[cfg(feature = "test-support")]
            if testing::ordinary_reduction() {
                return self.compute(t, depth, fuel);
            }
            let index = slot(name, args);
            if let Some(bucket) = fuel.demands.get(index) {
                for saved in bucket.iter().flatten() {
                    if saved.cost < fuel.steps
                        && depth + saved.height < DEPTH_LIMIT
                        && saved.input == *t
                    {
                        fuel.steps -= saved.cost;
                        fuel.peak = fuel.peak.max(depth + saved.height);
                        return saved.result.clone();
                    }
                }
            }
            // Isolate this trace's maximum, then propagate it even on
            // failure. A hit inside a candidate contributes its full height.
            let outer = std::mem::replace(&mut fuel.peak, depth);
            let before = fuel.steps;
            let cursor = self.fresh.get();
            let result = self.compute(t, depth, fuel);
            let peak = fuel.peak;
            fuel.peak = outer.max(peak);
            let cost = before - fuel.steps;
            // Positive slack excludes every exhausted subcall. Neither
            // fresh allocation nor a manifest write can be undone inside
            // reduction. Only store outputs with a cheaply cloned head.
            if cost >= 2
                && fuel.steps > 0
                && peak < DEPTH_LIMIT
                && self.fresh.get() == cursor
                && matches!(result.split().0, Const(_) | Local(..))
                && empty_caches(self, fuel.mode)
            {
                if fuel.demands.is_empty() {
                    fuel.demands.resize_with(SLOTS, || [None, None]);
                }
                let bucket = &mut fuel.demands[index];
                bucket[1] = bucket[0].take();
                bucket[0] = Some(Demand {
                    input: t.clone(),
                    result: result.clone(),
                    cost,
                    height: peak - depth,
                });
            }
            return result;
        }
        self.compute(t, depth, fuel)
    }

    fn compute(&self, t: &Term, depth: usize, fuel: &mut Fuel) -> Term {
        // Atomic literals cannot reduce or contain metas. Traversing a flat
        // literal list should not consume the budget for its enclosing call.
        if matches!(t, Nat(_) | Text(_)) {
            return t.clone();
        }
        // A suspended lambda does not compute. Beta is charged at the
        // application, and comparison opens both bodies at one rigid local.
        if depth >= DEPTH_LIMIT || fuel.steps == 0 || matches!(t, Lam(..)) {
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
                // A missing body fixes the leaf, not the application. An
                // opaque definition is not a miss, and zero has a literal step.
                let (mut head, inert_leaf) = match &**f {
                    Const(n) => match self.lookup_body(n) {
                        Some(body) if self.transparent(n) => (body, false),
                        Some(_) => (f.as_ref(), false),
                        None => (f.as_ref(), n != naktam_core::compact::ZERO),
                    },
                    Local(i, _) => match self.let_values.get(i) {
                        Some(value) => (value, false),
                        None => (f.as_ref(), true),
                    },
                    Ann(term, _) => (term.as_ref(), false),
                    _ => (f.as_ref(), false),
                };
                #[cfg(feature = "test-support")]
                let inert_leaf = inert_leaf && !testing::ordinary_reduction();
                #[cfg(feature = "test-support")]
                if mode == Reduction::Compute
                    && let Some(list) = testing::batch_list(self, t, head, depth, &mut fuel.steps)
                {
                    // The experimental batch does not report a depth trace.
                    fuel.peak = DEPTH_LIMIT;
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
                // The observed miss still holds after reducing the arguments.
                // Even at a cutoff this leaf visits one depth and costs no fuel.
                let mut g = if inert_leaf {
                    #[cfg(feature = "test-support")]
                    testing::demand::visit();
                    fuel.peak = fuel.peak.max(depth + 1);
                    Cow::Borrowed(f.as_ref())
                } else {
                    Cow::Owned(next(f))
                };
                if let Cow::Owned(App(h, mut prev)) = g {
                    prev.append(&mut xs);
                    xs = prev.into_vec();
                    g = Cow::Owned(Arc::unwrap_or_clone(h));
                }
                if let Const(n) = &*g {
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
                        Action::Unfold(body) => g = Cow::Owned(body.clone()),
                    }
                }
                if matches!(g, Cow::Borrowed(_)) && !xs.is_empty() {
                    return App(f.clone(), xs.into());
                }
                let g = g.into_owned();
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
                        _ => return App(Arc::new(g), xs.into()),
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
        fuel.peak = fuel.peak.max(depth);
        #[cfg(feature = "test-support")]
        let _clock = {
            testing::Clock::comparison_call();
            testing::Clock::comparison()
        };
        if a == b {
            return true;
        }
        if depth >= DEPTH_LIMIT || fuel.steps == 0 {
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
    fn declaration_demands_follow_let_changes_and_never_enter_a_seed() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("head"));
        let local = Local(7, "x".into());
        let t = call("alias", [local.clone()]);
        let expect = |env: &Environment, v: Term| {
            let expected = c("head").app(v);
            let result = env.nf(&t);
            assert_eq!(result, expected);
            assert_eq!(env.nf(&t), expected);
        };
        env.header_reductions = Some(Default::default());
        expect(&env, local.clone());
        env.bind_let(7, c("first"));
        expect(&env, c("first"));
        env.bind_let(7, c("second"));
        expect(&env, c("second"));
        env.restore_lets(BTreeMap::from([(7, c("restored"))]));
        expect(&env, c("restored"));
        // An external seed could supply both a populated table and a
        // substituted local. Neither may influence independent replay.
        let fresh = Kernel::new(&env, BTreeMap::new());
        assert!(fresh.env.header_reductions.is_none());
        expect(&fresh.env, local.clone());
        env.pop_let(7);
        expect(&env, local);
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn root_demands_charge_the_new_callers_budget_and_depth() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("next"));
        env.defs.insert("next".into(), c("head"));
        let t = call("alias", [c("x")]);
        let near_fuel = List(
            std::iter::repeat_n(c("alias"), 2047)
                .chain([t.clone()])
                .collect(),
        );
        let near_depth = (0..95).fold(t.clone(), |x, _| List(vec![x]));
        for outer in [near_fuel, near_depth] {
            env.header_reductions = Some(Default::default());
            assert_eq!(env.nf(&t), c("head").app(c("x")));
            let control = testing::with_call_local(|| env.nf(&outer));
            let actual = env.nf(&outer);
            assert_eq!(actual, control);
            let mut tail = &actual;
            while let List(xs) = tail {
                tail = xs.last().unwrap();
            }
            assert_eq!(tail, &t);
        }
    }

    #[test]
    fn inert_head_is_retained_only_while_unbound() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("arg".into(), c("value"));
        for head in [c("f"), Local(7, "f".into())] {
            let t = head.clone().app(c("arg"));
            let result = env.nf(&t);
            assert_eq!(result, head.app(c("value")));
            assert!(std::ptr::eq(t.split().0, result.split().0));
        }
        env.bind_let(7, c("bound"));
        env.defs.insert("f".into(), c("defined"));
        assert_eq!(
            env.nf(&Local(7, "f".into()).app(c("arg"))),
            call("bound", [c("value")])
        );
        assert_eq!(
            env.nf(&call("f", [c("arg")])),
            call("defined", [c("value")])
        );
    }

    #[test]
    fn missing_body_does_not_skip_dispatch_or_the_head_visit() {
        use naktam_core::compact::{NIL, SUCC, ZERO};
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let zero = Nat(0u8.into());
        assert_eq!(env.nf(&call(SUCC, [c(ZERO)])), Nat(1u8.into()));
        assert_eq!(env.nf(&call(NIL, [c("Nat")])), List(vec![]));
        assert_eq!(env.nf(&call(ZERO, [c("arg")])), zero.app(c("arg")));

        // With no arguments only the head visit can raise the peak. A
        // cutoff there must still make an enclosing demand ineligible.
        for head in [c("missing"), Local(42, "x".into())] {
            let t = App(Arc::new(head.clone()), vec![].into());
            for steps in [1, 10] {
                let mut fuel = Fuel::new(Reduction::Compute);
                fuel.steps = steps;
                assert_eq!(env.reduce(&t, DEPTH_LIMIT - 1, &mut fuel), head);
                assert_eq!((fuel.steps, fuel.peak), (steps - 1, DEPTH_LIMIT));
            }
        }
    }

    #[test]
    fn two_normalizations_share_only_inside_a_declaration() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("head"));
        let t = call("alias", [c("x"), c("y")]);
        env.header_reductions = Some(Reductions::default());
        let first = env.nf(&t);
        let second = env.nf(&t);
        assert_eq!(first, second);
        assert_eq!(first.split().1.as_ptr(), second.split().1.as_ptr());
        env.header_reductions = None;
        let fresh = env.nf(&t);
        assert_eq!(first, fresh);
        assert_ne!(first.split().1.as_ptr(), fresh.split().1.as_ptr());
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn repeated_demands_preserve_cutoffs_effects_and_observations() {
        use testing::{header, header_reads, without_reuse};
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("target"));
        env.defs.insert("strings".into(), c("items"));
        env.defs
            .insert("items".into(), List(vec![Text("s".into())]));
        let binder = Lam(2, "y".into(), Box::new(Local(7, "x".into())));
        env.defs.insert(
            "capture".into(),
            Lam(7, "x".into(), Box::new(c("H").app(binder))),
        );
        let x = Local(2, "y".into());
        let demand = call("alias", [x.clone(), c("missing")]);
        let parent = c("outer").app(demand.clone());
        let capture = c("capture").app(x);
        let manifest = c("alias").app(c("strings"));
        let pair = |x: Term| List(vec![x.clone(), x]);
        let inputs = [
            pair(call("missing", [c("strings"), c("alias")])),
            pair(Local(7, "x".into()).app(capture.clone())),
            pair(call(
                naktam_core::compact::SUCC,
                [c(naktam_core::compact::ZERO)],
            )),
            // First a shallow hit inside the parent, then demand that
            // parent where its child may no longer fit the depth limit.
            List(vec![demand.clone(), parent.clone(), List(vec![parent])]),
            pair(capture.clone()),
            pair(manifest.clone()),
            pair(call(
                "#subst",
                [
                    c("Nat"),
                    demand.clone(),
                    demand.clone(),
                    c("Type"),
                    c("P"),
                    c("#proof"),
                    demand.clone(),
                ],
            )),
            // Same bucket, distinct local labels.
            List(vec![
                demand.clone(),
                call("alias", [Local(2, "other".into()), c("missing")]),
                demand,
            ]),
        ];
        for mode in [Reduction::Compute, Reduction::WithLaws] {
            for depth in [0, 89, 90, 91, 92, 93, 94, 95, 96] {
                for steps in 0..24 {
                    for term in &inputs {
                        let run = || {
                            env.fresh.set(100);
                            env.text_lists.borrow_mut().clear();
                            let mut fuel = Fuel::new(mode);
                            fuel.steps = steps;
                            let mut out = None;
                            let reads = header_reads(|| {
                                let _header = header();
                                out = Some(env.reduce(term, depth, &mut fuel));
                            });
                            (
                                out,
                                fuel.steps,
                                fuel.peak,
                                env.fresh.get(),
                                env.text_lists.take(),
                                reads,
                            )
                        };
                        assert_eq!(
                            run(),
                            without_reuse(run),
                            "depth={depth} steps={steps} term={term}"
                        );
                    }
                }
            }
        }
        env.fresh.set(100);
        env.nf(&pair(capture));
        assert_eq!(env.fresh.get(), 102);
        env.nf(&pair(manifest));
        assert!(env.text_lists.borrow().contains_key("strings"));
    }

    #[test]
    fn cycling_projection_arguments_keep_distinct_demands_available() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("head"));
        let terms = (1..=3)
            .map(|id| c("alias").app(c("project").app(Local(id, "x".into()))))
            .collect::<Vec<_>>();
        let mut fuel = Fuel::new(Reduction::Compute);
        let first = env.reduce(&terms[0], 1, &mut fuel);
        for term in &terms[1..] {
            assert_ne!(first, env.reduce(term, 1, &mut fuel));
        }
        let again = env.reduce(&terms[0], 1, &mut fuel);
        assert_eq!(first, again);
        assert_eq!(first.split().1.as_ptr(), again.split().1.as_ptr());
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn deep_slot_collisions_preserve_residuals_and_charges() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("head"));
        let wrapped = |leaf| (0..12).fold(leaf, |t, _| c("project").app(t));
        let input = |id, name: &str| c("alias").app(wrapped(Local(id, name.into())));
        let terms = [input(3, "x"), input(4, "x"), input(3, "renamed")];
        assert!(
            terms
                .iter()
                .all(|t| slot("alias", t.split().1) == slot("alias", terms[0].split().1))
        );
        let list = List(terms.iter().chain(&terms).cloned().collect());
        for depth in [0, 79, 81, 96] {
            for steps in [2, 15, 31, 4096] {
                let run = || {
                    let mut fuel = Fuel::new(Reduction::Compute);
                    fuel.steps = steps;
                    let result = env.reduce(&list, depth, &mut fuel);
                    (result, fuel.steps, fuel.peak)
                };
                assert_eq!(run(), testing::without_reuse(run));
            }
        }
    }

    #[test]
    fn equal_buckets_do_not_imply_equal_arguments_or_environments() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let input = |v: &str| call("alias", [c("first"), c(v), c("last")]);
        let lhs = input("left");
        let rhs = input("right");
        assert_eq!(slot("alias", lhs.split().1), slot("alias", rhs.split().1));
        for head in ["firstHead", "newHead"] {
            env.defs.insert("alias".into(), c(head));
            let List(out) = env.nf(&List(vec![lhs.clone(), rhs.clone(), lhs.clone()])) else {
                unreachable!()
            };
            assert_eq!(out[0], out[2]);
            assert_eq!(out[0].named().0, head);
            assert_eq!(out[1].named().0, head);
            assert_eq!(out[0].split().1[1], c("left"));
            assert_eq!(out[1].split().1[1], c("right"));
        }
    }

    #[test]
    fn repeated_demands_share_a_completed_reduction() {
        let mut env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        env.defs.insert("alias".into(), c("head"));
        let demand = || call("alias", [c("x"), c("y")]);
        let term = List(vec![demand(), demand()]);
        let mut fuel = Fuel::new(Reduction::Compute);
        let List(out) = env.reduce(&term, 0, &mut fuel) else {
            unreachable!()
        };
        assert_eq!(out[0], call("head", [c("x"), c("y")]));
        assert_eq!(out[1], out[0]);
        assert_eq!(fuel.steps, 4096 - 5);
        assert_eq!(out[0].split().1.as_ptr(), out[1].split().1.as_ptr());
    }

    #[test]
    fn substitution_shares_only_fixed_heads_and_still_visits_arguments() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let target = Local(7, "x".into());
        for head in [c("f"), Local(8, "x".into())] {
            let t = head.clone().app(target.clone());
            for result in [
                env.subst(&t, 7, &c("y")),
                subst_owned(&env, t.clone(), 7, &c("y")),
            ] {
                assert_eq!(result, head.clone().app(c("y")));
                assert!(std::ptr::eq(t.split().0, result.split().0));
                assert_eq!(t.split().1, &[target.clone()]);
            }
        }
        // A shared lambda head that captures the replacement needs an
        // independent rename at each occurrence, in the same order.
        let app = Lam(8, "y".into(), Box::new(target)).app(c("a"));
        let t = List(vec![app.clone(), app.clone()]);
        let replacement = Local(8, "outside".into());
        env.fresh.set(100);
        let expected = env.subst(&t, 7, &replacement);
        let end = env.fresh.replace(100);
        assert_eq!(end, 102);
        let result = subst_owned(&env, t.clone(), 7, &replacement);
        assert_eq!(result, expected);
        assert_eq!(env.fresh.get(), end);
        assert!(app.free(7));
        assert!(!app.free(8));
    }

    #[test]
    fn a_new_head_keeps_or_extends_a_warm_argument_vector_in_order() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let term = Local(7, "function".into()).app(c("a")).app(c("b"));
        let App(_, args) = &term else { unreachable!() };
        assert!(args.unchanged_by_subst(7));
        for replace in [c("g"), c("g").app(c("prefix"))] {
            let expected = replace.clone().app(c("a")).app(c("b"));
            for result in [
                env.subst(&term, 7, &replace),
                subst_owned(&env, term.clone(), 7, &replace),
            ] {
                assert_eq!(result, expected);
                if matches!(replace, Const(_)) {
                    assert_eq!(result.split().1.as_ptr(), args.as_ptr());
                }
            }
        }
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn edits_to_warm_arguments_match_copying_substitution_and_fresh_order() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        let target = Local(1, "target".into());
        let capture = Lam(2, "inner".into(), Box::new(target.clone()));
        let source = c("g").app(c("f").app(c("unchanged")));
        let App(_, original) = &source else {
            unreachable!()
        };
        assert!(original.unchanged_by_subst(1));
        for inserted in [
            List(vec![c("before"), capture.clone()]),
            capture.clone().annotated(capture.clone()),
            Pi(
                Mode::Explicit,
                1,
                "inner".into(),
                Box::new(capture.clone()),
                Box::new(target),
            ),
            App(
                Arc::new(c("malformed").app(c("nested"))),
                vec![capture.clone()].into(),
            ),
            App(Arc::new(c("empty")), vec![].into()),
            Case(
                (),
                vec![(Pattern::variable("x".into(), Default::default()), capture)],
            ),
            Local(usize::BITS, "collision".into()),
        ] {
            let mut term = source.clone();
            let App(_, outer) = &mut term else {
                unreachable!()
            };
            let App(_, inner) = &mut outer[0] else {
                unreachable!()
            };
            inner[0] = inserted;
            let value = Local(2, "outside".into());
            env.fresh.set(100);
            let expected = testing::with_copying_substitution(|| env.subst(&term, 1, &value));
            let cursor = env.fresh.replace(100);
            assert_eq!(env.subst(&term, 1, &value), expected);
            assert_eq!(env.fresh.replace(100), cursor);
            assert_eq!(subst_owned(&env, term, 1, &value), expected);
            assert_eq!(env.fresh.get(), cursor);
            assert!(original.unchanged_by_subst(1));
        }
    }

    #[test]
    fn substitution_recognizes_repeated_children_beyond_the_probe_budget() {
        let env = Environment {
            state: State::default(),
            globals: BTreeMap::new(),
        };
        // Each child fits the 128-node probe. Scanning it twice does not.
        let child = call("many", (0..80).map(|_| c("x")));
        let term = call("both", [child.clone(), child]);
        let result = env.subst(&term, 42, &c("unused"));
        assert_eq!(result, term);
        assert_eq!(result.split().1.as_ptr(), term.split().1.as_ptr());
    }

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
        let nested = App(Arc::new(c("a").app(c("b"))), vec![c("c")].into());
        let empty = App(Arc::new(c("ty")), vec![].into());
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
            App(Arc::new(target.clone()), vec![].into()),
            App(
                Arc::new(target.clone().app(c("a"))),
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
