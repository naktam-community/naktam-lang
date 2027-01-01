//! Test-only observations for forged submissions and reference comparisons.
//! Not linked by the normal verification or execution dependency.
use super::*;

pub fn highest(t: &Term) -> Id {
    super::highest(t)
}

pub trait Probe {
    fn environment(&mut self) -> &mut Environment;
    fn into_environment(self) -> Environment;
    fn locals_empty(&self) -> bool;
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term);
    fn classifier(&mut self, ty: &Term) -> Checked<()>;
    fn check(&mut self, term: &Term, ty: &Term) -> Checked<()>;
    fn infer(&mut self, term: &Term) -> Checked<Term>;
    fn reserve(&self, largest: Id) -> Checked<()>;
}

impl Probe for Kernel {
    fn environment(&mut self) -> &mut Environment {
        &mut self.env
    }
    fn into_environment(self) -> Environment {
        self.env
    }
    fn locals_empty(&self) -> bool {
        self.locals.is_empty()
    }
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term) {
        self.bind(name, domain)
    }
    fn classifier(&mut self, ty: &Term) -> Checked<()> {
        self.classifier(ty)
    }
    fn check(&mut self, term: &Term, ty: &Term) -> Checked<()> {
        self.check(term, ty)
    }
    fn infer(&mut self, term: &Term) -> Checked<Term> {
        self.infer(term)
    }
    fn reserve(&self, largest: Id) -> Checked<()> {
        self.reserve(largest)
    }
}

// Observe a successful pass in header order. No access to the environment,
// no callbacks into the checker, and no terms retained by the profiler.
#[derive(Default)]
pub struct Sample {
    pub elapsed: std::time::Duration,
    pub unfolded: BTreeSet<String>,
    pub candidates: BTreeSet<String>,
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct HeaderReads {
    pub bodies: BTreeSet<String>,
    pub layouts: BTreeSet<String>,
}

#[derive(Default)]
struct Trace {
    headers: Vec<HeaderReads>,
    current: Option<HeaderReads>,
}

thread_local! {
    static SAMPLES: RefCell<Option<Vec<Sample>>> = const { RefCell::new(None) };
    static ACTIVE: RefCell<Option<Sample>> = const { RefCell::new(None) };
    static READS: RefCell<Option<Trace>> = const { RefCell::new(None) };
    static CANDIDATE_TYPES: RefCell<Option<BTreeSet<String>>> = const { RefCell::new(None) };
}

// Observe only this disposable check, including misses and failed candidates.
// The caller cannot retrieve the copied environment or use it for replay.
pub fn candidate_reads(kernel: Kernel, body: &Term, ty: &Term) -> (bool, BTreeSet<String>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            CANDIDATE_TYPES.take();
        }
    }
    CANDIDATE_TYPES.with_borrow_mut(|slot| {
        assert!(slot.is_none());
        *slot = Some(BTreeSet::new());
    });
    let _reset = Reset;
    (kernel.candidate(body, ty), CANDIDATE_TYPES.take().unwrap())
}

pub(super) fn read_type(name: &str) {
    CANDIDATE_TYPES.with_borrow_mut(|slot| {
        if let Some(reads) = slot
            && !reads.contains(name)
        {
            reads.insert(name.into());
        }
    });
}

// Separate from the unfolding census: looking at a lambda to decide whether
// to force an argument is a dependency even when no unfolding step follows.
// Trace only the elaboration requested by the caller, never its later replay.
pub fn body_reads(run: impl FnOnce()) -> Vec<BTreeSet<String>> {
    header_reads(run).into_iter().map(|r| r.bodies).collect()
}

pub fn header_reads(run: impl FnOnce()) -> Vec<HeaderReads> {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            READS.take();
        }
    }
    READS.with_borrow_mut(|slot| {
        assert!(slot.is_none());
        *slot = Some(Trace::default());
    });
    let _reset = Reset;
    run();
    let trace = READS.take().unwrap();
    assert!(trace.current.is_none(), "unfinished header");
    trace.headers
}

// Both crates use the same observed lookup in the experiment. Do not expose
// a separate function for the frontend to report what it thinks it read.
pub fn lookup_body<'a>(state: &'a State, name: &str) -> Option<&'a Term> {
    state.lookup_body(name)
}

pub fn lookup_constructor<'a>(state: &'a State, name: &str) -> Option<&'a [Slot]> {
    state.lookup_constructor(name)
}

pub fn lookup_recursor<'a>(state: &'a State, name: &str) -> Option<&'a Recursor> {
    state.lookup_recursor(name)
}

pub fn lookup_family<'a>(state: &'a State, name: &str) -> Option<&'a [String]> {
    read_layout(name);
    state.families.get(name).map(Vec::as_slice)
}

pub(super) fn read_layout(name: &str) {
    READS.with_borrow_mut(|slot| {
        if let Some(trace) = slot {
            let reads = &mut trace
                .current
                .as_mut()
                .expect("layout read outside a header")
                .layouts;
            if !reads.contains(name) {
                reads.insert(name.into());
            }
        }
    });
}

pub(super) fn read_body(name: &str) {
    READS.with_borrow_mut(|slot| {
        if let Some(trace) = slot {
            let reads = &mut trace
                .current
                .as_mut()
                .expect("body read outside a header")
                .bodies;
            if !reads.contains(name) {
                reads.insert(name.into());
            }
        }
    });
}

pub fn observe<T>(run: impl FnOnce() -> T) -> (T, Vec<Sample>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            SAMPLES.take();
        }
    }
    SAMPLES.with_borrow_mut(|slot| {
        assert!(slot.is_none());
        *slot = Some(Vec::new());
    });
    let _reset = Reset;
    (run(), SAMPLES.take().unwrap())
}

pub struct Timer(Option<std::time::Instant>);

pub fn header() -> Option<Timer> {
    let tracing = READS.with_borrow_mut(|slot| {
        if let Some(trace) = slot {
            assert!(trace.current.is_none(), "nested header");
            trace.current = Some(HeaderReads::default());
        }
        slot.is_some()
    });
    let start = SAMPLES.with_borrow(|s| {
        s.as_ref().map(|_| {
            assert!(ACTIVE.replace(Some(Sample::default())).is_none());
            std::time::Instant::now()
        })
    });
    (tracing || start.is_some()).then_some(Timer(start))
}

impl Drop for Timer {
    fn drop(&mut self) {
        if let Some(start) = self.0 {
            let mut sample = ACTIVE.take().unwrap();
            sample.elapsed = start.elapsed();
            SAMPLES.with_borrow_mut(|s| s.as_mut().unwrap().push(sample));
        }
        READS.with_borrow_mut(|slot| {
            if let Some(trace) = slot {
                trace.headers.push(trace.current.take().unwrap());
            }
        });
    }
}

pub(super) fn unfolded(name: &str) {
    ACTIVE.with_borrow_mut(|sample| {
        if let Some(sample) = sample
            && !sample.unfolded.contains(name)
        {
            sample.unfolded.insert(name.into());
        }
    });
}

pub fn candidate(name: &str) {
    ACTIVE.with_borrow_mut(|sample| {
        if let Some(sample) = sample {
            sample.candidates.insert(name.into());
        }
    });
}

// Opt-in timing of one recheck. Normalization is a subset of each phase,
// never a third phase to add to wall time. Don't retain inputs or results.
#[derive(Default, Debug)]
pub struct Phase {
    pub elapsed: std::time::Duration,
    pub normalization: std::time::Duration,
    pub calls: usize,
}

#[derive(Default, Debug)]
pub struct Profile {
    pub replay: Phase,
    pub export: Phase,
    pub work: Work,
    exporting: bool,
    timing_nf: bool,
    comparing: bool,
    call_stack: Vec<(CallKind, std::time::Instant, std::time::Duration)>,
    pub calls: [CallStats; 5],
    pub nf_roots: [[usize; 8]; 6],
    pub nf_constants: BTreeMap<String, usize>,
    pub nf_by_root: [std::time::Duration; 8],
    pub nf_app_heads: BTreeMap<String, (usize, std::time::Duration, usize)>,
    nf_active_visits: Option<usize>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum CallKind {
    Check,
    Infer,
    Application,
    LetBody,
    Convert,
}

#[derive(Default, Debug)]
pub struct CallStats {
    pub calls: usize,
    pub inclusive: std::time::Duration,
    pub exclusive: std::time::Duration,
}

/// Inclusive diagnostic timings. These overlap normalization and one another
/// only where explicitly nested; they are not added to phase wall time.
#[derive(Default, Debug)]
pub struct Work {
    pub validation: std::time::Duration,
    pub scope_scan: std::time::Duration,
    pub preflight: std::time::Duration,
    pub checking: std::time::Duration,
    pub data: std::time::Duration,
    pub serialization: std::time::Duration,
    pub comparison: std::time::Duration,
    pub substitution: std::time::Duration,
    pub comparison_calls: usize,
    pub substitution_calls: usize,
    pub application_arguments: usize,
    pub application_dependent: usize,
    pub application_normalized: usize,
    pub substitution_nodes: usize,
    pub substitution_replacements: usize,
    pub substitution_capture_fallbacks: usize,
}

#[derive(Debug, Default)]
pub struct CaptureCounts {
    pub compound_checks: usize,
    pub target_present: usize,
    pub binder_present: usize,
    pub body_nodes: usize,
    pub value_nodes: usize,
    pub value_nodes_if_target: usize,
}

#[derive(Clone, Copy)]
pub(super) enum WorkKind {
    Validation,
    ScopeScan,
    Preflight,
    Checking,
    Data,
    Serialization,
    Substitution,
}

fn free_nodes(term: &Term, id: Id) -> (bool, usize) {
    fn go(term: &Term, id: Id, nodes: &mut usize) -> bool {
        *nodes += 1;
        match term {
            Local(i, _) => *i == id,
            Lam(i, _, body) => *i != id && go(body, id, nodes),
            Pi(_, i, _, domain, body) => go(domain, id, nodes) || (*i != id && go(body, id, nodes)),
            _ => {
                let mut found = false;
                term.children(|child| found = found || go(child, id, nodes));
                found
            }
        }
    }
    let mut nodes = 0;
    let found = go(term, id, &mut nodes);
    (found, nodes)
}

thread_local! {
    static CAPTURES: RefCell<Option<CaptureCounts>> = const { RefCell::new(None) };
}

/// Counterfactual scans can dominate normalization. Use a separate, untimed
/// replay so neither the plain control nor the phase clocks include them.
pub fn capture_census<T>(run: impl FnOnce() -> T) -> (T, CaptureCounts) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            CAPTURES.take();
        }
    }
    CAPTURES.with_borrow_mut(|slot| {
        assert!(slot.is_none());
        *slot = Some(CaptureCounts::default());
    });
    let _reset = Reset;
    (run(), CAPTURES.take().unwrap())
}

// Only the opt-in census evaluates both orders. Never use this shadow
// traversal to make a capture decision or scan an argument on a plain run.
pub(super) fn capture_check(body: &Term, id: Id, value: &Term, i: Id) {
    CAPTURES.with_borrow_mut(|p| {
        let Some(p) = p.as_mut() else { return };
        let (target, body_nodes) = free_nodes(body, id);
        let (binder, value_nodes) = free_nodes(value, i);
        p.compound_checks += 1;
        p.target_present += usize::from(target);
        p.binder_present += usize::from(binder);
        p.body_nodes += body_nodes;
        p.value_nodes += value_nodes;
        if target {
            p.value_nodes_if_target += value_nodes;
        }
    });
}

pub(super) fn substitution_node(replaced: bool) {
    PROFILE.with_borrow_mut(|p| {
        let Some(p) = p.as_mut() else { return };
        p.work.substitution_nodes += 1;
        p.work.substitution_replacements += usize::from(replaced);
    });
}

pub(super) fn substitution_fallback() {
    PROFILE.with_borrow_mut(|p| {
        let Some(p) = p.as_mut() else { return };
        p.work.substitution_capture_fallbacks += 1;
    });
}

pub(super) fn application_argument(dependent: bool, normalized: bool) {
    PROFILE.with_borrow_mut(|p| {
        let Some(p) = p.as_mut() else { return };
        p.work.application_arguments += 1;
        p.work.application_dependent += usize::from(dependent);
        p.work.application_normalized += usize::from(normalized);
    });
}

thread_local! {
    static PROFILE: RefCell<Option<Profile>> = const { RefCell::new(None) };
}

pub fn profile(kernel: Kernel, proposal: &Submission<'_>) -> (Result<Executable>, Profile) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            PROFILE.take();
        }
    }
    PROFILE.with_borrow_mut(|slot| {
        assert!(slot.is_none());
        *slot = Some(Profile::default());
    });
    let _reset = Reset;
    let result = kernel.recheck(proposal);
    (result, PROFILE.take().unwrap())
}

pub(super) struct Clock(std::time::Instant, bool, Option<usize>, Option<String>);

impl Clock {
    pub(super) fn call(kind: CallKind) -> Option<CallClock> {
        PROFILE.with_borrow_mut(|p| {
            let p = p.as_mut()?;
            p.call_stack
                .push((kind, std::time::Instant::now(), std::time::Duration::ZERO));
            Some(CallClock(kind))
        })
    }
    pub(super) fn work(kind: WorkKind) -> Option<WorkClock> {
        PROFILE.with_borrow(|p| {
            p.as_ref()
                .map(|_| WorkClock(std::time::Instant::now(), kind))
        })
    }
    pub(super) fn phase() -> Option<Self> {
        demand::next_phase();
        PROFILE.with_borrow(|p| {
            p.as_ref()
                .map(|_| Self(std::time::Instant::now(), false, None, None))
        })
    }
    pub(super) fn nf(term: &Term) -> Option<Self> {
        PROFILE.with_borrow_mut(|p| {
            let p = p.as_mut()?;
            if p.timing_nf {
                return None;
            }
            p.timing_nf = true;
            let parent = p.call_stack.last().map_or(5, |(kind, _, _)| *kind as usize);
            if let Const(name) = term {
                *p.nf_constants.entry(name.clone()).or_default() += 1;
            }
            let app_head = if matches!(term, App(..)) {
                let name = term.named().0.to_owned();
                let entry = p.nf_app_heads.entry(name.clone()).or_default();
                entry.0 += 1;
                p.nf_active_visits = Some(0);
                Some(name)
            } else {
                None
            };
            let root = match term {
                Const(_) => 0,
                Local(..) => 1,
                Pi(..) => 2,
                Lam(..) => 3,
                App(..) => 4,
                _ => 7,
            };
            p.nf_roots[parent][root] += 1;
            Some(Self(std::time::Instant::now(), true, Some(root), app_head))
        })
    }
}

pub(super) struct CallClock(CallKind);

impl Drop for CallClock {
    fn drop(&mut self) {
        PROFILE.with_borrow_mut(|p| {
            let Some(p) = p else { return };
            let (kind, start, child) = p.call_stack.pop().expect("balanced call clock");
            assert!(std::mem::discriminant(&kind) == std::mem::discriminant(&self.0));
            let elapsed = start.elapsed();
            let stats = &mut p.calls[kind as usize];
            stats.calls += 1;
            stats.inclusive += elapsed;
            stats.exclusive += elapsed.saturating_sub(child);
            if let Some((_, _, parent_child)) = p.call_stack.last_mut() {
                *parent_child += elapsed;
            }
        });
    }
}

pub(super) struct WorkClock(std::time::Instant, WorkKind);

impl Drop for WorkClock {
    fn drop(&mut self) {
        let elapsed = self.0.elapsed();
        PROFILE.with_borrow_mut(|p| {
            let Some(p) = p else { return };
            let slot = match self.1 {
                WorkKind::Validation => &mut p.work.validation,
                WorkKind::ScopeScan => &mut p.work.scope_scan,
                WorkKind::Preflight => &mut p.work.preflight,
                WorkKind::Checking => &mut p.work.checking,
                WorkKind::Data => &mut p.work.data,
                WorkKind::Serialization => &mut p.work.serialization,
                WorkKind::Substitution => &mut p.work.substitution,
            };
            *slot += elapsed;
            if matches!(self.1, WorkKind::Substitution) {
                p.work.substitution_calls += 1;
            }
        });
    }
}

pub(super) struct ComparisonClock(std::time::Instant);

impl Clock {
    pub(super) fn comparison() -> Option<ComparisonClock> {
        PROFILE.with_borrow_mut(|p| {
            let p = p.as_mut()?;
            if p.comparing {
                return None;
            }
            p.comparing = true;
            Some(ComparisonClock(std::time::Instant::now()))
        })
    }

    pub(super) fn comparison_call() {
        PROFILE.with_borrow_mut(|p| {
            if let Some(p) = p.as_mut() {
                p.work.comparison_calls += 1;
            }
        });
    }
}

impl Drop for ComparisonClock {
    fn drop(&mut self) {
        PROFILE.with_borrow_mut(|p| {
            let p = p.as_mut().unwrap();
            p.comparing = false;
            p.work.comparison += self.0.elapsed();
        });
    }
}

impl Drop for Clock {
    fn drop(&mut self) {
        let elapsed = self.0.elapsed();
        PROFILE.with_borrow_mut(|p| {
            let p = p.as_mut().unwrap();
            let phase = if p.exporting {
                &mut p.export
            } else {
                &mut p.replay
            };
            if self.1 {
                p.timing_nf = false;
                phase.calls += 1;
                if let Some(root) = self.2 {
                    p.nf_by_root[root] += elapsed;
                }
                if let Some(name) = &self.3
                    && let Some((_, total, visits)) = p.nf_app_heads.get_mut(name)
                {
                    *total += elapsed;
                    *visits += p.nf_active_visits.take().unwrap_or_default();
                }
                phase.normalization += elapsed;
            } else {
                phase.elapsed = elapsed;
                p.exporting = true;
            }
        });
    }
}

// Optional differential control. Borrowed substitution consults only the
// fresh supply. Never roll back or mutate the real checker's counter.
thread_local! {
    static COMPARE: Cell<Option<usize>> = const { Cell::new(None) };
}

pub fn compare_substitutions<T>(run: impl FnOnce() -> T) -> (T, usize) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            COMPARE.set(None);
        }
    }
    assert!(COMPARE.get().is_none());
    COMPARE.set(Some(0));
    let _reset = Reset;
    (run(), COMPARE.get().unwrap())
}

pub(super) fn reference_subst(start: Id, t: &Term, id: Id, value: &Term) -> Option<(Term, Id)> {
    let count = COMPARE.get()?;
    COMPARE.set(Some(count + 1));
    let env = Environment {
        state: State::default(),
        globals: BTreeMap::new(),
    };
    env.fresh.set(start);
    let term = with_copying_substitution(|| env.subst(t, id, value));
    Some((term, env.fresh.get()))
}

// Independent of the observer. Use the original copying implementation as
// a differential control in the verifier; absent in a normal dependency.
thread_local! {
    static CALL_LOCAL: Cell<bool> = const { Cell::new(false) };
    static NO_DEMANDS: Cell<bool> = const { Cell::new(false) };
    static COPY_SUBST: Cell<bool> = const { Cell::new(false) };
    static COPY_LISTS: Cell<bool> = const { Cell::new(false) };
    static BATCH_LISTS: Cell<bool> = const { Cell::new(false) };
}

fn control<T>(flag: &'static std::thread::LocalKey<Cell<bool>>, run: impl FnOnce() -> T) -> T {
    struct Reset(&'static std::thread::LocalKey<Cell<bool>>);
    impl Drop for Reset {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }
    assert!(!flag.get());
    flag.set(true);
    let _reset = Reset(flag);
    run()
}

// Disable both shortcuts, including recursive borrowed substitutions.
// This is an observation control, not a second checker.
pub fn with_copying_substitution<T>(run: impl FnOnce() -> T) -> T {
    if copying_substitution() {
        return run();
    }
    control(&COPY_SUBST, run)
}

/// Keep within-call demand reuse but disable sharing between normalizations.
pub fn with_call_local<T>(run: impl FnOnce() -> T) -> T {
    control(&CALL_LOCAL, run)
}

pub(super) fn call_local() -> bool {
    CALL_LOCAL.get()
}

pub fn without_reuse<T>(run: impl FnOnce() -> T) -> T {
    control(&NO_DEMANDS, run)
}

pub(super) fn ordinary_reduction() -> bool {
    NO_DEMANDS.get()
}

pub(super) fn copying_substitution() -> bool {
    COPY_SUBST.get()
}

pub fn with_copying_lists<T>(run: impl FnOnce() -> T) -> T {
    assert!(!COPY_LISTS.get() && !BATCH_LISTS.get());
    control(&COPY_LISTS, run)
}

pub fn with_batched_lists<T>(run: impl FnOnce() -> T) -> T {
    assert!(!COPY_LISTS.get() && !BATCH_LISTS.get());
    control(&BATCH_LISTS, run)
}

pub(super) fn copying_lists() -> bool {
    COPY_LISTS.get()
}

// Differential experiment only. The normalizer has already looked through
// the outer head for demand prediction and charged the first application.
// Accept only repeated identical heads, directly or via the exact implicit
// wrapper. Never look through a computed tail, open type or solved meta.
pub(super) fn batch_list(
    env: &State,
    t: &Term,
    head: &Term,
    depth: usize,
    steps: &mut usize,
) -> Option<Term> {
    use naktam_core::compact::{CONS, ZERO};
    if !BATCH_LISTS.get() {
        return None;
    }
    let (Const(name), [Const(ty), _, App(..)]) = t.split() else {
        return None;
    };
    // `listCons = ListCons` elaborates to a lambda over the hidden type.
    // The wrapper adds a delta, a second application and another visit to
    // the reduced tail root. The first beta is part of application.
    let (per, extra_depth) = match head {
        Const(n) if name == CONS && n == CONS => (2, 0),
        Lam(i, _, body)
            if *i != 0
                && name != CONS
                && matches!(body.named(), (CONS, [Local(j, _)]) if i == j) =>
        {
            (5, 1)
        }
        _ => return None,
    };
    if env.families.contains_key(name)
        || env.recursors.contains_key(name)
        || (name != CONS && env.lookup_constructor(name).is_some())
        || env.families.contains_key(CONS)
        || env.recursors.contains_key(CONS)
        || env.host_layouts.contains_key(CONS)
        || env.list_operations.contains_key(CONS)
        || env.integer(CONS).is_some()
        || ty == ZERO
    {
        return None;
    }
    let mut n = 0;
    let mut tail = t;
    while let (Const(op), [Const(a), Nat(_) | Text(_), rest]) = tail.split() {
        n += 1;
        // The initial charge cancels the cost of the literal tail root.
        if op != name || a != ty || depth + n + extra_depth >= 96 || n * per > *steps {
            return None;
        }
        tail = rest;
    }
    let List(xs) = tail else { return None };
    // Probe only keys the ordinary path is guaranteed to read, in order.
    if n < 2
        || !xs.iter().all(|x| matches!(x, Nat(_) | Text(_)))
        || env.lookup_body(ty).is_some()
        || env.lookup_body(CONS).is_some()
    {
        return None;
    }
    if name != CONS {
        unfolded(name);
    }
    let mut items = Vec::with_capacity(n + xs.len());
    let mut node = t;
    for _ in 0..n {
        let [_, x, rest] = node.split().1 else {
            unreachable!()
        };
        items.push(x.clone());
        node = rest;
    }
    items.extend_from_slice(xs);
    *steps -= n * per;
    demand::batched(n, xs.len());
    Some(List(items))
}

/// Passive counters for one elaboration followed by one recheck. Retain
/// bounded name totals, never terms, environments or per-application traces.
pub mod demand {
    use super::*;
    use naktam_core::compact::SUCC;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Shape {
        Direct,
        Supplied,
        Partial,
        Global,
        Other,
    }
    use Shape::*;
    pub const SHAPES: [Shape; 5] = [Direct, Supplied, Partial, Global, Other];

    // The syntax-only prediction, plus a separate control for binders that
    // would be consumed by arguments already present in this application.
    // Never look up a global, solve a meta or substitute an operand here.
    pub fn shape(id: Id, body: &Term, remaining: usize) -> Shape {
        classify(id, body, remaining).0
    }

    fn classify(id: Id, mut body: &Term, mut remaining: usize) -> (Shape, Option<(&str, &[Term])>) {
        let mut known = Direct;
        let mut budget = 12;
        while budget > 0 {
            budget -= 1;
            match body {
                Local(i, _) if *i == id => return (known, None),
                Ann(x, _) => body = x,
                Lam(i, _, next) if *i != id => {
                    if remaining == 0 {
                        return (Partial, None);
                    }
                    remaining -= 1;
                    known = Supplied;
                    body = next;
                }
                App(f, xs) if !xs.is_empty() && budget > 0 => {
                    budget -= 1;
                    match &**f {
                        Local(i, _) if *i == id => return (known, None),
                        Const(n) if n == SUCC => {
                            body = &xs[0];
                            remaining = 0;
                        }
                        Const(name) => return (Global, Some((name, xs))),
                        _ => return (Other, None),
                    }
                }
                _ => return (Other, None),
            }
        }
        (Other, None)
    }

    #[derive(Default, Debug, PartialEq, Eq)]
    pub struct Sites {
        pub operands: usize,
        pub skipped: usize,
        pub visits: usize,
        pub betas: usize,
    }

    #[derive(Default, Debug, PartialEq, Eq)]
    pub struct Traffic {
        pub operands: usize,
        pub visits: usize,
        pub forwarded: usize,
        pub forwarded_visits: usize,
    }

    #[derive(Default, Debug, PartialEq, Eq)]
    pub struct Counts {
        pub visits: usize,
        pub outside: usize,
        pub hidden: usize,
        pub sites: [Sites; SHAPES.len()],
        names: BTreeMap<String, usize>,
        traffic: Vec<Traffic>,
        pub overflow: usize,
        pub lists: Lists,
        pub after_beta: Lists,
        pub constructed: Lists,
        pub reused: Lists,
        pub batches: usize,
        pub heads: usize,
        pub shifts: usize,
    }

    #[derive(Default, Debug, PartialEq, Eq)]
    pub struct Lists {
        pub roots: usize,
        pub elements: usize,
        pub flat: usize,
        pub literals: usize,
    }

    impl Lists {
        fn record(&mut self, len: usize, flat: bool) {
            self.roots += 1;
            self.elements += len;
            if flat {
                self.flat += 1;
                self.literals += len;
            }
        }
    }

    impl Counts {
        pub fn destinations(&self) -> impl Iterator<Item = (&str, &Traffic)> {
            self.names
                .iter()
                .map(|(n, i)| (n.as_str(), &self.traffic[*i]))
        }

        // Index only at the operand boundary. Visits through a deeply nested
        // expression need neither a name lookup nor a clone of the name.
        fn destination(&mut self, name: &str, args: &[Term], id: Id) -> Option<(usize, bool)> {
            let index = if name.len() > 256 {
                None
            } else if let Some(index) = self.names.get(name) {
                Some(*index)
            } else if self.names.len() < 1024 {
                let index = self.traffic.len();
                self.names.insert(name.to_owned(), index);
                self.traffic.push(Traffic::default());
                Some(index)
            } else {
                None
            };
            let Some(index) = index else {
                self.overflow += 1;
                return None;
            };
            let forwarded = args
                .iter()
                .take(8)
                .any(|x| matches!(x, Local(i, _) if *i == id));
            let row = &mut self.traffic[index];
            row.operands += 1;
            row.forwarded += usize::from(forwarded);
            Some((index, forwarded))
        }
    }

    struct Active {
        shape: Shape,
        destination: Option<(usize, bool)>,
    }

    #[derive(Default)]
    struct Trace {
        phases: [Counts; 3],
        phase: usize,
        active: Option<Active>,
        origin: Option<Origin>,
    }
    thread_local! {
        static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
    }

    pub fn measure<T>(run: impl FnOnce() -> T) -> (T, [Counts; 3]) {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                TRACE.take();
            }
        }
        TRACE.with_borrow_mut(|slot| {
            assert!(slot.is_none());
            *slot = Some(Trace::default());
        });
        let _reset = Reset;
        let result = run();
        let trace = TRACE.take().unwrap();
        assert!(trace.active.is_none() && trace.origin.is_none());
        (result, trace.phases)
    }

    pub(super) fn next_phase() {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                assert!(t.active.is_none() && t.origin.is_none());
                t.phase += 1;
                assert!(t.phase < t.phases.len(), "expected at most one recheck");
            }
        });
    }

    // Attribute every reduction entry exactly once, to the nearest enclosing
    // visible lambda operand. Hidden heads don't start another such scope.
    pub(crate) fn visit() {
        PROFILE.with_borrow_mut(|p| {
            if let Some(p) = p.as_mut()
                && let Some(visits) = &mut p.nf_active_visits
            {
                *visits += 1;
            }
        });
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                let c = &mut t.phases[t.phase];
                c.visits += 1;
                if let Some(active) = &t.active {
                    c.sites[active.shape as usize].visits += 1;
                    if let Some((index, forwarded)) = active.destination {
                        let row = &mut c.traffic[index];
                        row.visits += 1;
                        row.forwarded_visits += usize::from(forwarded);
                    }
                } else {
                    c.outside += 1;
                }
            }
        });
    }

    pub(crate) struct Argument(Option<Active>);
    impl Drop for Argument {
        fn drop(&mut self) {
            TRACE.with_borrow_mut(|slot| slot.as_mut().unwrap().active = self.0.take());
        }
    }

    pub(crate) fn argument(head: &Term, remaining: usize) -> Option<Argument> {
        TRACE.with_borrow_mut(|slot| {
            let t = slot.as_mut()?;
            let c = &mut t.phases[t.phase];
            let Lam(id, _, body) = head else {
                c.hidden += 1;
                return None;
            };
            let (shape, target) = classify(*id, body, remaining);
            let destination = target.and_then(|(n, xs)| c.destination(n, xs, *id));
            c.sites[shape as usize].operands += 1;
            Some(Argument(t.active.replace(Active { shape, destination })))
        })
    }

    pub(crate) fn skipped() {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                t.phases[t.phase].sites[t.active.as_ref().unwrap().shape as usize].skipped += 1;
            }
        });
    }

    // Follow only exact, fully supplied lambda prefixes ending in a named
    // application. Substitution cannot move slots under a constant head.
    // Exclude arguments prepended by head reduction, and ambiguous binders.
    pub(crate) fn forwarded(mut g: &Term, values: &[Term], supplied: usize) -> u8 {
        if values.len() != supplied || supplied > 8 || !TRACE.with_borrow(Option::is_some) {
            return 0;
        }
        let mut binders = [0; 8];
        for i in 0..supplied {
            let Lam(id, _, body) = g else { return 0 };
            if *id == 0 || binders[..i].contains(id) {
                return 0;
            }
            binders[i] = *id;
            g = body;
        }
        let (Const(_), args) = g.split() else {
            return 0;
        };
        let mut mask = 0;
        for (i, arg) in args.iter().take(8).enumerate() {
            if let Local(id, _) = arg
                && let Some(j) = binders[..supplied].iter().position(|b| b == id)
                && matches!(values[j], List(_))
            {
                mask |= 1 << i;
            }
        }
        mask
    }

    // Compare addresses only, never dereference them. The scope borrows the
    // immutable result until after reduction and restores the parent on drop.
    // A sibling with equal contents is not a forwarded occurrence.
    enum Origin {
        Beta(*const Term, u8),
        Built(*const Term),
    }

    pub(crate) struct Scope<'a> {
        parent: Option<Origin>,
        _borrow: &'a Term,
    }

    impl Drop for Scope<'_> {
        fn drop(&mut self) {
            TRACE.with_borrow_mut(|slot| slot.as_mut().unwrap().origin = self.parent.take());
        }
    }

    fn enter(t: &Term, origin: Origin) -> Option<Scope<'_>> {
        TRACE.with_borrow_mut(|slot| {
            Some(Scope {
                parent: slot.as_mut()?.origin.replace(origin),
                _borrow: t,
            })
        })
    }

    pub(crate) fn constructed(t: &Term) -> Option<Scope<'_>> {
        if !matches!(t, List(_)) {
            return None;
        }
        enter(t, Origin::Built(t))
    }

    pub(crate) fn reused(len: usize) {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                t.phases[t.phase].reused.record(len, true);
            }
        });
    }

    pub(super) fn batched(n: usize, tail: usize) {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                let c = &mut t.phases[t.phase];
                c.batches += 1;
                c.heads += n;
                c.shifts += n * tail + n * (n - 1) / 2;
            }
        });
    }

    pub(crate) fn applied(t: &Term, mask: u8) -> Option<Scope<'_>> {
        if mask == 0 {
            return None;
        }
        let (Const(_), args) = t.split() else {
            return None;
        };
        enter(t, Origin::Beta(args.as_ptr(), mask))
    }

    pub(crate) fn list(term: &Term, xs: &[Term]) {
        TRACE.with_borrow_mut(|slot| {
            let Some(t) = slot else { return };
            let c = &mut t.phases[t.phase];
            let flat = xs.iter().all(|x| matches!(x, Text(_) | Nat(_)));
            c.lists.record(xs.len(), flat);
            match &t.origin {
                Some(Origin::Built(root)) if std::ptr::eq(*root, term) => {
                    c.constructed.record(xs.len(), flat)
                }
                Some(Origin::Beta(base, mask))
                    if (0..8).any(|i| {
                        mask & (1 << i) != 0 && std::ptr::eq(base.wrapping_add(i), term)
                    }) =>
                {
                    c.after_beta.record(xs.len(), flat)
                }
                _ => (),
            }
        });
    }

    // Independent second sample after head reduction and earlier beta steps.
    // The two populations need not match, even in size.
    pub(crate) fn beta(id: Id, body: &Term, remaining: usize) {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                let s = shape(id, body, remaining);
                t.phases[t.phase].sites[s as usize].betas += 1;
            }
        });
    }
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[test]
    fn counted_free_scans_match_term_free_and_short_circuit() {
        let local = Local(7, "x".into());
        let terms = [
            c("global"),
            local.clone(),
            Lam(7, "x".into(), Box::new(local.clone())),
            Pi(
                Mode::Explicit,
                7,
                "x".into(),
                Box::new(local.clone()),
                Box::new(Local(8, "y".into())),
            ),
            c("f").app(local.clone()).app(Local(8, "y".into())),
            Ann(Box::new(local.clone()), Box::new(c("Type"))),
            List(vec![c("head"), local.clone()]),
            Meta(7),
            Certificate(7),
            Nat(0u8.into()),
            Text("plain".into()),
        ];
        for term in terms {
            for id in [7, 8, 9] {
                let (found, _) = free_nodes(&term, id);
                assert_eq!(found, term.free(id), "term={term:?}, id={id}");
            }
        }
        let absent_after_head = c("f").app(Local(7, "x".into())).app(Local(8, "y".into()));
        let (_, visited) = free_nodes(&absent_after_head, 7);
        assert_eq!(
            visited, 3,
            "the free scan should stop at the first matching child"
        );
    }
}
