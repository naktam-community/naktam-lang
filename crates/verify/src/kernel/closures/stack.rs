//! Test-only iterative interpreter of the recursive demand strategies. The
//! recursive machine remains the oracle. No recursive eval, apply, force or
//! comparison calls here, and no proof authority or call-result cache.
use super::*;
use compare::{COMPARISON_LIMIT, DEPTH_LIMIT};
use demand::{Demand::*, Force, Update};

// Logical depth counts nested evaluations, not outstanding continuations.
// A tail call needs no frame but still consumes depth and work.
enum Step<'a> {
    Eval(&'a Term, Scope<'a>, usize),
    Apply(Value<'a>, Value<'a>, usize),
    Return(Value<'a>),
}
use Step::*;

enum Frame<'a> {
    Product(&'a Mode, Id, &'a str, &'a Term, Scope<'a>),
    Arguments(&'a [Term], Scope<'a>, usize),
    ApplyToResult(Value<'a>, usize),
    Iter(Args<'a>, u32, u32, usize),
    Feed(Value<'a>, usize),
    Update(Update<'a>),
}

// Comparison can invoke evaluation but never the reverse. Store only one
// continuation per level, even for very wide neutral spines.
enum Pair<'a> {
    Values(Value<'a>, Value<'a>, usize),
    Ranges(Shared<Closure<'a>>, Shared<Closure<'a>>, usize),
    Args(Args<'a>, Args<'a>, usize, usize),
}

const MAX_FRAMES: usize = 2048;
const DEEP_PROBE: usize = 65_537;
const POLICIES: [(Demand, bool); 7] = [
    (Strict, false),
    (Leaf, false),
    (Name, false),
    (Need, false),
    (Need, true),
    (Selective, true),
    (Refresh, true),
];
struct Machine<'a> {
    m: Experiment<'a>,
    frames: Vec<Frame<'a>>,
    frame_limit: usize,
    peak: usize,
    depth_limit: usize,
    skip_unobserved: bool,
    skipped: usize,
}

impl<'a> Machine<'a> {
    fn new(
        env: &'a Environment,
        live: &'a Cell<usize>,
        demand: Demand,
        depth_limit: usize,
        frame_limit: usize,
    ) -> Self {
        assert!(frame_limit <= MAX_FRAMES);
        Self {
            m: Experiment::strategy(env, live, demand),
            frames: Vec::with_capacity(frame_limit),
            frame_limit,
            peak: 0,
            depth_limit,
            skip_unobserved: false,
            skipped: 0,
        }
    }

    fn push(&mut self, frame: Frame<'a>) -> Outcome<()> {
        if self.frames.len() == self.frame_limit {
            // An update has already installed its local depth meter.
            if let Frame::Update(u) = frame {
                u.finish(&mut self.m, None);
            }
            return Err(Stop::FrameLimit);
        }
        self.frames.push(frame);
        self.peak = self.peak.max(self.frames.len());
        Ok(())
    }

    fn call(&mut self, f: &Closure<'a>, arg: Operand<'a>, depth: usize) -> Outcome<Step<'a>> {
        self.m.charge_beta()?;
        Ok(Eval(f.body, self.m.bind(f, arg)?, depth))
    }

    fn run(&mut self, step: Step<'a>) -> Outcome<Value<'a>> {
        debug_assert!(self.frames.is_empty());
        let result = self.drive(step);
        // Unwind on any resource or fragment error. A pending update is
        // never a completed result, even if an inner force succeeded.
        while let Some(frame) = self.frames.pop() {
            if let Frame::Update(u) = frame {
                u.finish(&mut self.m, None);
            }
        }
        result
    }

    fn drive(&mut self, mut step: Step<'a>) -> Outcome<Value<'a>> {
        loop {
            step = match step {
                Eval(t, scope, depth) => {
                    if depth >= self.depth_limit {
                        return Err(Stop::EvalDepth);
                    }
                    self.m.work.visit()?;
                    let d = depth + 1;
                    self.m.deepest = self.m.deepest.max(d);
                    match t {
                        Nat(n) => {
                            Return(Value::Number(n.try_into().map_err(|_| Stop::Unsupported)?))
                        }
                        Pi(mode, id, name, a, b) => {
                            self.push(Frame::Product(mode, *id, name, b, scope.clone()))?;
                            Eval(a, scope, d)
                        }
                        Ann(x, _) => Eval(x, scope, d),
                        Const(n) => match Experiment::constant(n) {
                            Some(v) => Return(v),
                            None => Eval(self.m.env.defs.get(n).ok_or(Stop::Unsupported)?, None, d),
                        },
                        Local(i, _) => {
                            let x = self.m.lookup(*i, &scope)?;
                            match self.m.begin_force(x, d, self.depth_limit)? {
                                Force::Ready(v) => Return(v),
                                Force::Eval(t, caller, update) => {
                                    if let Some(u) = update {
                                        // The saved caller is older than this cell. Once
                                        // the lookup scope is gone, any surviving binding
                                        // (even via a shared scope) keeps a second owner.
                                        drop(scope);
                                        if self.skip_unobserved && u.unobserved() {
                                            self.skipped += 1;
                                            // Merge depth back into the outer force now;
                                            // the operand still runs at the same depth.
                                            u.finish(&mut self.m, None);
                                        } else {
                                            self.push(Frame::Update(u))?;
                                        }
                                    }
                                    Eval(t, caller, d)
                                }
                            }
                        }
                        Lam(i, name, b) => {
                            Return(Value::Function(self.m.close(*i, name, b, &scope)?))
                        }
                        App(f, args) => {
                            if !args.is_empty() {
                                self.push(Frame::Arguments(args, scope.clone(), d))?;
                            }
                            Eval(f, scope, d)
                        }
                        _ => return Err(Stop::Unsupported),
                    }
                }
                Apply(f, arg, d) => {
                    self.m.work.visit()?;
                    match f {
                        Value::Function(f) => self.call(&f, Operand::Ready(arg), d)?,
                        Value::Spine(Head::Global(SUCC), xs) if xs.is_empty() => {
                            Return(self.m.successor(arg)?)
                        }
                        Value::Spine(Head::Global("recNat"), xs)
                            if xs.len() == 3 && !matches!(arg, Value::Spine(..)) =>
                        {
                            let Value::Number(n @ 0..=MAX_DEPTH) = arg else {
                                return Err(Stop::Unsupported);
                            };
                            let acc = xs[1].clone();
                            if n != 0 {
                                self.push(Frame::Iter(xs, 0, n, d))?;
                            }
                            Return(acc)
                        }
                        Value::Spine(h, xs) => {
                            Return(Value::Spine(h, xs.append(&self.m.heap, arg)?))
                        }
                        _ => return Err(Stop::Unsupported),
                    }
                }
                Return(v) => match self.frames.pop() {
                    None => return Ok(v),
                    Some(Frame::Product(mode, i, name, b, scope)) => Return(Value::Product(
                        mode,
                        self.m.heap.alloc(v)?,
                        self.m.close(i, name, b, &scope)?,
                    )),
                    Some(Frame::Arguments(xs, scope, d)) => {
                        let (x, tail) = xs.split_first().unwrap();
                        if !tail.is_empty() {
                            self.push(Frame::Arguments(tail, scope.clone(), d))?;
                        }
                        match v {
                            Value::Function(f) if self.m.delays(&f)? => {
                                self.m.work.visit()?;
                                let arg = self.m.suspend(x, &scope)?;
                                self.call(&f, arg, d)?
                            }
                            head => {
                                self.push(Frame::ApplyToResult(head, d))?;
                                Eval(x, scope, d)
                            }
                        }
                    }
                    Some(Frame::ApplyToResult(head, d)) => Apply(head, v, d),
                    Some(Frame::Iter(xs, i, n, d)) => {
                        self.m.work.visit()?;
                        let f = xs[2].clone();
                        if i + 1 < n {
                            self.push(Frame::Iter(xs, i + 1, n, d))?;
                        }
                        self.push(Frame::Feed(v, d))?;
                        Apply(f, Value::Number(i), d)
                    }
                    Some(Frame::Feed(acc, d)) => Apply(v, acc, d),
                    Some(Frame::Update(u)) => {
                        u.finish(&mut self.m, Some(&v));
                        Return(v)
                    }
                },
            };
        }
    }

    fn compare(&mut self, a: &'a Term, b: &'a Term) -> Outcome<bool> {
        let left = self.run(Eval(a, None, 0))?;
        let right = self.run(Eval(b, None, 0))?;
        let mut pending = Vec::with_capacity(DEPTH_LIMIT + 1);
        pending.push(Pair::Values(left, right, 0));
        while let Some(pair) = pending.pop() {
            match pair {
                Pair::Values(a, b, depth) => {
                    if depth >= DEPTH_LIMIT || self.m.comparisons >= COMPARISON_LIMIT {
                        return Err(Stop::ComparisonLimit);
                    }
                    self.m.work.visit()?;
                    self.m.comparisons += 1;
                    let d = depth + 1;
                    match (a, b) {
                        (Value::Number(x), Value::Number(y)) if x == y => (),
                        (Value::Shift(i, x), Value::Shift(j, y)) if i == j => {
                            pending.push(Pair::Values((*x).clone(), (*y).clone(), d))
                        }
                        (x @ Value::Function(_), y @ Value::Function(_)) => {
                            let z = self.m.fresh();
                            let a = self.run(Apply(x, z.clone(), 0))?;
                            let b = self.run(Apply(y, z, 0))?;
                            pending.push(Pair::Values(a, b, d));
                        }
                        (Value::Product(m, x, p), Value::Product(n, y, q)) if m == n => {
                            pending.push(Pair::Ranges(p, q, d));
                            pending.push(Pair::Values((*x).clone(), (*y).clone(), d));
                        }
                        (Value::Spine(h, xs), Value::Spine(k, ys))
                            if h == k && xs.len() == ys.len() =>
                        {
                            if !xs.is_empty() {
                                pending.push(Pair::Args(xs, ys, 0, d));
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Pair::Ranges(p, q, d) => {
                    let z = self.m.fresh();
                    let left = self.m.bind(&p, Operand::Ready(z.clone()))?;
                    let a = self.run(Eval(p.body, left, 0))?;
                    let right = self.m.bind(&q, Operand::Ready(z))?;
                    let b = self.run(Eval(q.body, right, 0))?;
                    pending.push(Pair::Values(a, b, d));
                }
                Pair::Args(xs, ys, i, d) => {
                    let next = Pair::Values(xs[i].clone(), ys[i].clone(), d);
                    if i + 1 < xs.len() {
                        pending.push(Pair::Args(xs, ys, i + 1, d));
                    }
                    pending.push(next);
                }
            }
            debug_assert!(pending.len() <= DEPTH_LIMIT + 1);
        }
        Ok(true)
    }
}

pub(super) fn check(env: &Environment, a: &Term, b: &Term, expected: bool) {
    let live = Cell::new(0);
    for (demand, skip) in POLICIES {
        let mut reference = Experiment::strategy(env, &live, demand);
        assert_eq!(reference.compare(a, b), Ok(expected));
        for work in [reference.work.spent, reference.work.spent - 1] {
            let mut s = Machine::new(env, &live, demand, EVAL_DEPTH, 256);
            s.skip_unobserved = skip;
            s.m.work = Meter::new(work);
            let result = s.compare(a, b);
            assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
            assert_eq!(s.m.work.spent, work);
            if work == reference.work.spent {
                assert_eq!(result, Ok(expected), "{demand:?}: {a} vs {b}");
                assert_eq!(
                    (
                        s.m.deepest,
                        s.m.beta,
                        s.m.work.visits,
                        s.m.probes,
                        s.m.comparisons,
                        s.m.forces,
                        s.m.reused,
                        s.m.next_rigid
                    ),
                    (
                        reference.deepest,
                        reference.beta,
                        reference.work.visits,
                        reference.probes,
                        reference.comparisons,
                        reference.forces,
                        reference.reused,
                        reference.next_rigid
                    )
                );
            } else {
                assert_eq!(result, Err(Stop::WorkLimit));
            }
        }
    }
}

#[test]
fn depth_and_pending_frames() {
    let env = fixture();
    let live = Cell::new(0);
    let four = lit(4);
    eprintln!(
        "frame_bytes={} pair_bytes={}",
        size_of::<Frame>(),
        size_of::<Pair>()
    );
    for n in [4, 8, 12, 14] {
        let lhs = c("take").app(c(&format!("repeat{n}")).app(lit(4)));
        let goal = call("=", [c("Nat"), lhs.clone(), four.clone()]);
        let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        let proof = kernel.check(&c("#proof"), &goal).is_ok();
        assert_eq!(proof, n <= 8);
        for (demand, skip) in POLICIES {
            let mut reference = Experiment::strategy(&env, &live, demand);
            let decision = reference.compare(&lhs, &four);
            for limit in [EVAL_DEPTH, 2048, DEEP_PROBE] {
                let mut s = Machine::new(&env, &live, demand, limit, MAX_FRAMES);
                s.skip_unobserved = skip;
                let result = s.compare(&lhs, &four);
                eprintln!(
                    "stack n={n} {demand:?} skip={skip} proof={proof} limit={limit} {result:?} depth={} frames={} spent={} beta={} bytes={:?} skipped={} hits={}",
                    s.m.deepest,
                    s.peak,
                    s.m.work.spent,
                    s.m.beta,
                    s.m.heap.costs(),
                    s.skipped,
                    s.m.reused
                );
                assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
                if limit == EVAL_DEPTH {
                    assert_eq!(result, decision);
                    assert_eq!(
                        (s.m.deepest, s.m.work.spent, s.m.beta),
                        (reference.deepest, reference.work.spent, reference.beta)
                    );
                }
                let depth = match demand {
                    Strict | Leaf | Selective | Refresh => 2 * n + 3,
                    Name | Need => (4 << n) + 1,
                };
                if limit < depth {
                    assert_eq!(result, Err(Stop::EvalDepth));
                    assert_eq!(s.m.deepest, limit);
                } else if demand == Need && !skip && n >= 12 {
                    // Which guard fires first depends on the target's node layout.
                    assert!(matches!(result, Err(Stop::LiveLimit | Stop::FrameLimit)));
                } else {
                    assert_eq!(result, Ok(true));
                    assert_eq!(s.m.deepest, depth);
                    match demand {
                        Strict | Leaf | Selective | Refresh => assert_eq!(s.peak, n + 2),
                        Name => assert_eq!(s.peak, 4),
                        Need if skip => {
                            assert_eq!(s.skipped, 2 << n);
                            assert_eq!(s.peak, 5);
                        }
                        Need => assert_eq!(s.peak, 2 << n),
                    }
                }
            }
        }
    }
}

#[test]
fn a_pending_successor_is_not_an_update() {
    let env = fixture();
    let live = Cell::new(0);
    for n in [4, 8, 12] {
        // Unlike identity, NatSucc must do work after its operand returns.
        let lhs = c("take").app(c(&format!("change{n}")).app(lit(4)));
        let rhs = lit(4 + (1 << n));
        let goal = call("=", [c("Nat"), lhs.clone(), rhs.clone()]);
        let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        for (demand, skip) in [(Strict, false), (Name, false), (Need, true)] {
            let mut s = Machine::new(&env, &live, demand, DEEP_PROBE, MAX_FRAMES);
            s.skip_unobserved = skip;
            let result = s.compare(&lhs, &rhs);
            eprintln!(
                "successor n={n} {demand:?} skip={skip} {result:?} depth={} frames={} spent={} bytes={:?}",
                s.m.deepest,
                s.peak,
                s.m.work.spent,
                s.m.heap.costs()
            );
            if demand != Strict && n == 12 {
                assert_eq!(result, Err(Stop::FrameLimit));
                assert_eq!(s.peak, MAX_FRAMES);
            } else {
                assert_eq!(result, Ok(true));
                if demand != Strict {
                    assert!(s.peak >= 1 << n);
                }
            }
            assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
        }
    }
}

#[test]
fn independent_limits_release_all_frames() {
    let env = fixture();
    let live = Cell::new(0);
    let lhs = c("take").app(c("repeat8").app(lit(4)));
    let rhs = lit(4);
    for skip in [false, true] {
        let mut full = Machine::new(&env, &live, Need, DEEP_PROBE, MAX_FRAMES);
        full.skip_unobserved = skip;
        assert_eq!(full.compare(&lhs, &rhs), Ok(true));
        let (peak, total) = full.m.heap.costs();
        let limits = [
            full.peak,
            full.m.deepest,
            full.m.work.spent,
            full.m.beta,
            peak,
            total,
        ];
        let run = |[frames, depth, work, beta, bytes, allocation]: [usize; 6], expected| {
            let mut s = Machine::new(&env, &live, Need, depth, frames);
            s.skip_unobserved = skip;
            s.m.work = Meter::new(work);
            s.m.beta_limit = beta;
            s.m.heap = Heap::new(bytes, allocation);
            assert_eq!(s.compare(&lhs, &rhs), expected);
            assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
        };
        run(limits, Ok(true));
        for (i, error) in [
            Stop::FrameLimit,
            Stop::EvalDepth,
            Stop::WorkLimit,
            Stop::BetaLimit,
            Stop::LiveLimit,
            Stop::AllocationLimit,
        ]
        .into_iter()
        .enumerate()
        {
            let mut short = limits;
            short[i] -= 1;
            run(short, Err(error));
        }
    }
    let id = lam(1, var(1));
    let unbound = var(1);
    let mut s = Machine::new(&env, &live, Need, EVAL_DEPTH, 16);
    s.m.comparisons = COMPARISON_LIMIT - 1;
    assert_eq!(s.compare(&id, &id), Err(Stop::ComparisonLimit));
    assert_eq!(s.compare(&unbound, &id), Err(Stop::Unsupported));
    assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
}

#[test]
fn shared_scope_survives_failed_update_and_retry() {
    let env = fixture();
    let live = Cell::new(0);
    let term = c("take").app(lit(4));
    let local = var(1);
    for skip in [false, true] {
        let mut s = Machine::new(&env, &live, Need, EVAL_DEPTH, 8);
        s.skip_unobserved = skip;
        let f = s.m.close(1, "x", &local, &None).unwrap();
        let operand = s.m.suspend(&term, &None).unwrap();
        let scope = s.m.bind(&f, operand).unwrap();
        drop(f);
        let retained = s.m.heap.live();
        s.m.deepest = 42;
        // The lookup shares the binding, not a separate copy of its operand.
        // Reject first the update itself, then a frame underneath the update.
        for limit in [0, 1] {
            s.frame_limit = limit;
            assert!(matches!(
                s.run(Eval(&local, scope.clone(), 0)),
                Err(Stop::FrameLimit)
            ));
            assert_eq!(
                (s.m.deepest, s.frames.len(), s.m.heap.live()),
                (42, 0, retained)
            );
            assert_eq!((s.m.forces, s.m.reused, s.skipped), (limit + 1, 0, 0));
        }
        s.frame_limit = 8;
        for hits in [0, 1] {
            assert!(matches!(
                s.run(Eval(&local, scope.clone(), 0)),
                Ok(Value::Number(4))
            ));
            assert_eq!((s.m.forces, s.m.reused), (4, hits));
        }
        assert_eq!(s.skipped, usize::from(skip));
        drop(scope);
        assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
    }
}

#[test]
fn elision_preserves_sharing_in_a_neutral_spine() {
    let env = fixture();
    let equality = |x: Term| call("=", [c("Nat"), x.clone(), x]);
    let lhs = lam(1, equality(var(1))).app(c("linear14").app(lit(4)));
    let rhs = equality(lit(4));
    let goal = call("=", [c("Prop"), lhs.clone(), rhs.clone()]);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    kernel.reserve(highest(&goal)).unwrap();
    kernel.classifier(&goal).unwrap();
    kernel.check(&c("#proof"), &goal).unwrap();
    check(&env, &lhs, &rhs, true);
    let live = Cell::new(0);
    let mut s = Machine::new(&env, &live, Need, EVAL_DEPTH, 256);
    s.skip_unobserved = true;
    assert_eq!(s.compare(&lhs, &rhs), Ok(true));
    assert_eq!(s.m.reused, 1);
    assert!(s.skipped > 0);
    assert_eq!((live.get(), s.m.heap.live(), s.frames.len()), (0, 0, 0));
}

// Compare the two implementations even on exhaustion. Their retained bytes
// differ because the iterative machine can release a tail caller immediately.
fn measure<'a>(
    env: &'a Environment,
    live: &'a Cell<usize>,
    lhs: &'a Term,
    rhs: &'a Term,
    demand: Demand,
    label: &str,
    proof: bool,
) -> (Machine<'a>, Outcome<bool>) {
    let mut s = Machine::new(env, live, demand, EVAL_DEPTH, MAX_FRAMES);
    s.skip_unobserved = true;
    let result = s.compare(lhs, rhs);
    eprintln!(
        "{label} {demand:?} proof={proof} {result:?} depth={} frames={} work={} visits={} probes={} hits={} beta={} bytes={:?}",
        s.m.deepest,
        s.peak,
        s.m.work.spent,
        s.m.work.visits,
        s.m.probes,
        s.m.reused,
        s.m.beta,
        s.m.heap.costs()
    );
    let mut reference = Experiment::strategy(env, live, demand);
    assert_eq!(reference.compare(lhs, rhs), result);
    let counts = |m: &Experiment| {
        (
            m.deepest,
            m.work.spent,
            m.work.visits,
            m.probes,
            m.reused,
            m.beta,
        )
    };
    assert_eq!(counts(&reference), counts(&s.m));
    assert_eq!(
        (
            live.get(),
            s.m.heap.live(),
            reference.heap.live(),
            s.frames.len()
        ),
        (0, 0, 0, 0)
    );
    (s, result)
}

#[test]
fn selective_demand_at_the_original_limits() {
    let env = fixture();
    let live = Cell::new(0);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let costly = || c("change14").app(lit(4));
    let eq = |x: Term| call("=", [c("Nat"), x.clone(), x]);
    for (label, ty, lhs, rhs) in [
        ("discard", c("Nat"), c("skip").app(costly()), lit(4)),
        (
            "indirect",
            c("Nat"),
            call("twice", [c("skip"), costly()]),
            lit(4),
        ),
        (
            "duplicate",
            c("Prop"),
            lam(1, eq(var(1))).app(c("linear14").app(lit(4))),
            eq(lit(4)),
        ),
        (
            "identity",
            c("Nat"),
            c("take").app(c("repeat14").app(lit(4))),
            lit(4),
        ),
        ("successor", c("Nat"), c("take").app(costly()), lit(16388)),
    ] {
        let goal = call("=", [ty, lhs.clone(), rhs.clone()]);
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        let proof = kernel.check(&c("#proof"), &goal).is_ok();
        assert_eq!(proof, matches!(label, "discard" | "duplicate"));
        for demand in [Strict, Leaf, Need, Selective, Refresh] {
            let (s, result) = measure(&env, &live, &lhs, &rhs, demand, label, proof);
            if demand == Need && matches!(label, "identity" | "successor") {
                assert_eq!(result, Err(Stop::EvalDepth));
            } else {
                assert_eq!(result, Ok(true));
            }
            if matches!(demand, Selective | Refresh) {
                assert!(s.m.probes > 0 && s.m.probes < 256);
                match label {
                    "discard" | "indirect" => assert!(s.m.work.spent < 64),
                    "duplicate" => assert_eq!(s.m.reused, 1),
                    _ => assert!(s.peak <= 16 && s.m.deepest <= 32),
                }
            } else if demand == Leaf && label == "indirect" {
                assert!(s.m.work.spent > 250_000);
            }
        }
    }
}

#[test]
fn direct_composition_versus_fold() {
    let env = fixture();
    let live = Cell::new(0);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    for n in [4, 8, 12, 14] {
        let direct = (0..n).fold(lam(1, c(SUCC).app(var(1))), |f, _| c("twice").app(f));
        let lhs = c("take").app(direct.app(lit(4)));
        let rhs = lit(4 + (1 << n));
        let goal = call("=", [c("Nat"), lhs.clone(), rhs.clone()]);
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        let proof = kernel.check(&c("#proof"), &goal).is_ok();
        assert_eq!(proof, n <= 8);
        for demand in [Strict, Need, Selective, Refresh] {
            let (s, result) = measure(
                &env,
                &live,
                &lhs,
                &rhs,
                demand,
                &format!("direct n={n}"),
                proof,
            );
            match demand {
                Need | Selective if n >= 8 => assert_eq!(result, Err(Stop::EvalDepth)),
                Refresh if n == 14 => {
                    // A hit still owes the logical beta steps of the saved call.
                    assert_eq!(result, Err(Stop::BetaLimit));
                    assert!(s.m.deepest < EVAL_DEPTH);
                    let mut diagnostic = Machine::new(&env, &live, Refresh, EVAL_DEPTH, MAX_FRAMES);
                    diagnostic.skip_unobserved = true;
                    diagnostic.m.beta_limit = 65_536;
                    assert_eq!(diagnostic.compare(&lhs, &rhs), Ok(true));
                    assert!(diagnostic.m.beta > s.m.beta_limit);
                    eprintln!(
                        "direct n={n} diagnostic beta={} depth={} frames={} visits={}",
                        diagnostic.m.beta,
                        diagnostic.m.deepest,
                        diagnostic.peak,
                        diagnostic.m.work.visits
                    );
                    assert_eq!(
                        (
                            live.get(),
                            diagnostic.m.heap.live(),
                            diagnostic.frames.len()
                        ),
                        (0, 0, 0)
                    );
                }
                _ => assert_eq!(result, Ok(true)),
            }
            if demand == Refresh && n == 8 {
                assert!(s.m.reused > 0 && s.m.probes < 128);
                let mut short = Machine::new(&env, &live, Refresh, EVAL_DEPTH, MAX_FRAMES);
                short.skip_unobserved = true;
                short.m.work = Meter::new(s.m.work.spent - 1);
                assert_eq!(short.compare(&lhs, &rhs), Err(Stop::WorkLimit));
                assert_eq!(
                    (live.get(), short.m.heap.live(), short.frames.len()),
                    (0, 0, 0)
                );
            }
        }
    }
}
