//! Per-experiment ownership of semantic nodes. Count modeled heap bytes, not
//! the borrowed library, source syntax, readback, allocator overhead or RSS.
use super::*;
use std::{ops::Deref, rc::Rc};

#[derive(Clone, Copy, Default)]
struct Usage {
    live: usize,
    peak: usize,
    total: usize,
}

pub(super) struct Heap {
    usage: Rc<Cell<Usage>>,
    live_limit: usize,
    total_limit: usize,
}

// Strict nodes point to older nodes only. Demand cells can replace a saved
// scope with a result built from that scope alone (see demand.rs). The ledger
// outlives any returned value but owns no nodes.
pub(super) type Shared<T> = Rc<Node<T>>;
pub(super) struct Node<T> {
    data: T,
    usage: Rc<Cell<Usage>>,
    bytes: usize,
}

impl<T> Deref for Node<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.data
    }
}

impl<T> Drop for Node<T> {
    fn drop(&mut self) {
        let mut usage = self.usage.get();
        usage.live -= self.bytes;
        self.usage.set(usage);
    }
}

impl Heap {
    pub(super) fn new(live_limit: usize, total_limit: usize) -> Self {
        Self {
            usage: Rc::default(),
            live_limit,
            total_limit,
        }
    }

    pub(super) fn alloc<T>(&self, data: T) -> Outcome<Shared<T>> {
        self.allocate(0, || data)
    }

    // Reserve before constructing the node or its variable-length buffer.
    // Model two machine words for Rc's counters. Cloning a handle is free.
    fn allocate<T>(&self, extra: usize, init: impl FnOnce() -> T) -> Outcome<Shared<T>> {
        let bytes = size_of::<(usize, usize, Node<T>)>()
            .checked_add(extra)
            .ok_or(Stop::LiveLimit)?;
        let mut usage = self.usage.get();
        if bytes > self.live_limit - usage.live {
            return Err(Stop::LiveLimit);
        }
        if bytes > self.total_limit - usage.total {
            return Err(Stop::AllocationLimit);
        }
        usage.live += bytes;
        usage.peak = usage.peak.max(usage.live);
        usage.total += bytes;
        self.usage.set(usage);
        Ok(Rc::new(Node {
            data: init(),
            usage: self.usage.clone(),
            bytes,
        }))
    }

    pub(super) fn live(&self) -> usize {
        self.usage.get().live
    }

    pub(super) fn costs(&self) -> (usize, usize) {
        let u = self.usage.get();
        (u.peak, u.total)
    }
}

// Empty heads (including rigid tokens) need no allocation. An extension
// replaces the small immutable argument buffer; account for overlap with
// the old buffer and never let Vec growth or Rc::make_mut bypass the budget.
#[derive(Clone, Default)]
pub(super) struct Args<'a>(Option<Shared<Vec<Value<'a>>>>);

impl<'a> Deref for Args<'a> {
    type Target = [Value<'a>];
    fn deref(&self) -> &Self::Target {
        self.0.as_ref().map_or(&[], |xs| xs.as_slice())
    }
}

impl<'a> Args<'a> {
    pub(super) fn append(&self, heap: &Heap, arg: Value<'a>) -> Outcome<Self> {
        let len = self.len() + 1;
        let bytes = len.checked_mul(size_of::<Value>()).ok_or(Stop::LiveLimit)?;
        let next = heap.allocate(bytes, || {
            let mut xs = Vec::with_capacity(len);
            xs.extend_from_slice(self);
            xs.push(arg);
            xs
        })?;
        Ok(Self(Some(next)))
    }
}

// A tiny function escaping a block of independently constructed functions.
// The kernel checks every binding, even when the result ignores all of them.
pub(super) fn block(n: Id, result: Term) -> Term {
    (1..=n)
        .rev()
        .fold(result, |body, i| lam(i, body).app(c("repeat14")))
}

#[test]
fn a_closed_leaf_need_not_retain_its_surroundings() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let unary = arrow(c("Nat"), c("Nat"));
    let live = Cell::new(0);
    eprintln!("bindings trim retained_bindings retained_bytes peak_bytes allocated_bytes");
    for n in [0, 1, 8, 32] {
        let term = block(n, lam(100, var(100)));
        kernel.reserve(highest(&term)).unwrap();
        kernel.check(&term, &unary).unwrap();
        for trim in [false, true] {
            let mut m = Experiment::new(&env, &live, true);
            m.trim_leaf = trim;
            let f = m.eval(&term, &None).unwrap();
            let usage = m.heap.usage.get();
            eprintln!(
                "{n} {trim} {} {} {} {}",
                live.get(),
                usage.live,
                usage.peak,
                usage.total
            );
            assert_eq!(live.get(), if trim { 0 } else { n as usize * 15 });
            let saved = f.clone();
            assert_eq!(m.heap.usage.get().total, usage.total);
            assert!(matches!(m.apply(f, Value::Number(7)), Ok(Value::Number(7))));
            assert_eq!(m.heap.live(), usage.live);
            drop(saved);
            assert_eq!((live.get(), m.heap.live()), (0, 0));
        }
    }
    // A leaf referring to an *outer* local must still capture it.
    let captured = lam(1, lam(2, var(1))).app(lit(9));
    kernel.check(&captured, &unary).unwrap();
    let mut m = Experiment::new(&env, &live, true);
    let f = m.eval(&captured, &None).unwrap();
    assert_eq!(live.get(), 1);
    assert!(matches!(m.apply(f, Value::Number(7)), Ok(Value::Number(9))));
    assert_eq!((live.get(), m.heap.live()), (0, 0));
}

// Use limits measured in the same process rather than assuming a particular
// pointer width or enum layout. A negative answer also requires enough space.
pub(super) fn check_limits(
    env: &Environment,
    lhs: &Term,
    rhs: &Term,
    expected: bool,
    demand: Demand,
    memo: bool,
) -> (usize, usize) {
    let live = Cell::new(0);
    let machine = || Experiment {
        memo,
        ..Experiment::strategy(env, &live, demand)
    };
    let mut m = machine();
    assert_eq!(m.compare(lhs, rhs), Ok(expected));
    let Usage {
        live: bytes,
        peak,
        total,
    } = m.heap.usage.get();
    assert_eq!((live.get(), bytes), (0, 0));
    let run = |max_live, max_total, decision| {
        let mut m = machine();
        m.heap = Heap::new(max_live, max_total);
        assert_eq!(
            m.compare(lhs, rhs),
            decision,
            "{lhs} vs {rhs}, {demand:?} memo={memo}"
        );
        let usage = m.heap.usage.get();
        assert!(usage.peak <= max_live && usage.total <= max_total);
        assert_eq!((live.get(), usage.live, m.eval_depth), (0, 0, 0));
    };
    run(peak, total, Ok(expected));
    if peak != 0 {
        run(peak - 1, total, Err(Stop::LiveLimit));
        run(peak, total - 1, Err(Stop::AllocationLimit));
    }
    (peak, total)
}

#[test]
fn live_and_cumulative_limits_are_independent() {
    let env = fixture();
    eprintln!("case memo peak_bytes allocated_bytes");
    for (name, expected) in [("repeat14", true), ("change14", false)] {
        let lhs = c(name);
        let rhs = lam(1, var(1));
        for memo in [false, true] {
            let (peak, total) = check_limits(&env, &lhs, &rhs, expected, Demand::Strict, memo);
            eprintln!("{name} {memo} {peak} {total}");
            assert!(peak < total);
        }
    }
}

#[test]
fn repeated_sessions_release_their_entire_graph() {
    let env = fixture();
    let live = Cell::new(0);
    let lhs = block(1, lam(100, var(100)));
    let rhs = lam(1, var(1));
    for i in 0..1024 {
        let mut m = Experiment::new(&env, &live, i % 2 == 0);
        let ledger = Rc::downgrade(&m.heap.usage);
        assert_eq!(m.compare(&lhs, &rhs), Ok(true));
        assert_eq!((live.get(), m.heap.live()), (0, 0));
        drop(m);
        assert!(ledger.upgrade().is_none());
    }
}
