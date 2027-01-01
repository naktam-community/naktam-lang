//! Test-only, sufficient (not necessary) conditions for demanding an input
//! while evaluating a closure body. Never force a binding to learn its demand.
use super::*;

// Includes the application, its head, each lexical link and the final leaf.
// Even a wide spine or a long chain of captures gets just one small budget.
const LOOKAHEAD: usize = 12;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Hint {
    Demanded,
    Unknown,
    // A captured callee might become known through ordinary evaluation.
    Retry,
}

impl Operand<'_> {
    fn callee(&self, policy: Demand) -> Hint {
        let hint = |v: &Value<'_>| match v {
            Value::Function(f) => f.hint.get(),
            _ => Hint::Unknown,
        };
        match self {
            Self::Ready(v) => hint(v),
            Self::Deferred(cell) if policy == Demand::Refresh => match &*cell.borrow() {
                demand::Delay::Pending(..) => Hint::Retry,
                demand::Delay::Done { value, .. } => hint(value),
            },
            Self::Deferred(_) => Hint::Unknown,
        }
    }
}

impl<'a> Experiment<'a> {
    pub(super) fn predict(&mut self, id: Id, mut body: &Term, scope: &Scope<'a>) -> Outcome<Hint> {
        use Hint::*;
        let mut remaining = LOOKAHEAD;
        let mut probe = || -> Outcome<bool> {
            if remaining == 0 {
                return Ok(false);
            }
            self.work.visit()?;
            self.probes += 1;
            remaining -= 1;
            Ok(true)
        };
        while probe()? {
            match body {
                Local(i, _) if *i == id => return Ok(Demanded),
                Ann(x, _) => body = x,
                App(head, args) if !args.is_empty() && probe()? => {
                    // Evaluation must reach the head. Descend into the first
                    // operand only if the head is known to demand it. Never
                    // assume anything about later arguments of its result.
                    match &**head {
                        Const(n) if n == SUCC => (),
                        Local(i, _) if *i == id => return Ok(Demanded),
                        Local(i, _) => {
                            let mut cursor = scope;
                            let callee = loop {
                                let Some(binding) = cursor else {
                                    return Ok(Unknown);
                                };
                                if !probe()? {
                                    return Ok(Unknown);
                                }
                                if binding.id == *i {
                                    break binding.value.callee(self.demand);
                                }
                                cursor = &binding.outer;
                            };
                            if callee != Demanded {
                                return Ok(callee);
                            }
                        }
                        _ => return Ok(Unknown),
                    }
                    body = &args[0];
                }
                _ => return Ok(Unknown),
            }
        }
        Ok(Unknown)
    }
}

#[test]
fn same_body_different_callee() {
    let env = fixture();
    let live = Cell::new(0);
    let twice = c("twice");
    let take = c("take");
    let skip = c("skip");
    let mut m = Experiment::strategy(&env, &live, Demand::Selective);
    let compose = m.eval(&twice, &None).unwrap();
    let mut functions = Vec::new();
    // The recursor feeds its accumulated value directly to the step. These
    // are the same two captures in isolation, with identical lambda syntax.
    for (term, strict) in [(&take, true), (&skip, false)] {
        let f = m.eval(term, &None).unwrap();
        let Value::Function(g) = m.apply(compose.clone(), f).unwrap() else {
            panic!()
        };
        assert_eq!(g.hint.get() == Hint::Demanded, strict);
        functions.push(g);
    }
    assert!(std::ptr::eq(functions[0].body, functions[1].body));
    for (i, expected) in [(0, 9), (1, 4), (0, 9)] {
        let g = Value::Function(functions[i].clone());
        assert!(matches!(m.apply(g, Value::Number(9)), Ok(Value::Number(n)) if n == expected));
    }
    // An ordinary source application can instead bind a delayed callee.
    // It must remain unknown, even when its syntax happens to be `take`.
    let pending = m.suspend(&take, &None).unwrap();
    let Value::Function(f) = compose else {
        panic!()
    };
    let before = m.forces;
    let Value::Function(g) = m.call(&f, pending).unwrap() else {
        panic!()
    };
    assert_eq!(g.hint.get(), Hint::Unknown);
    assert_eq!(m.forces, before);
    drop((functions, f, g));
    assert_eq!((live.get(), m.heap.live()), (0, 0));
}

#[test]
fn lookahead_falls_back_but_work_exhaustion_stops() {
    let env = fixture();
    let live = Cell::new(0);
    let deep = (0..64).fold(var(1), |t, _| c(SUCC).app(t));
    let mut m = Experiment::strategy(&env, &live, Demand::Selective);
    m.work = Meter::new(LOOKAHEAD - 1);
    assert!(matches!(
        m.close(1, "x", &deep, &None),
        Err(Stop::WorkLimit)
    ));
    assert_eq!((m.work.spent, m.heap.live()), (LOOKAHEAD - 1, 0));
    m.work = Meter::new(LOOKAHEAD);
    let f = m.close(1, "x", &deep, &None).unwrap();
    assert_eq!(f.hint.get(), Hint::Unknown);
    assert_eq!(m.work.spent, LOOKAHEAD);
    m.work = Meter::new(1000);
    assert!(matches!(
        m.apply(Value::Function(f), Value::Number(2)),
        Ok(Value::Number(66))
    ));
    assert_eq!((live.get(), m.heap.live()), (0, 0));
}

// Measure the syntax-only part on admitted definitions. This is not an
// execution count: unopened binders have no known captured functions. In
// particular, an occurrence beneath another lambda need not be forced now.
#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_LIBRARY=NAME=DIR; see docs/DEMAND.md"]
fn project() -> anyhow::Result<()> {
    use naktam_kernel::testing::demand::{Shape, shape};
    let p = census::linked_project(|_| {})?;
    let (mut s, kernel) = PRELUDE.with(|base| (base.prelude_context(), base.kernel()));
    s.builtin = false;
    s.elaborate(&p);
    if !s.report.errors.is_empty() {
        return Err(diagnostics::Errors(s.report.errors).into());
    }
    let env = kernel.recheck_library(&s.submission(&p))?;
    let live = Cell::new(0);
    let mut m = Experiment::strategy(&env, &live, Demand::Selective);
    let mut total = 0;
    let mut absent = 0;
    let mut known = 0;
    let mut nested = 0;
    let mut global = 0;
    let mut pending = Vec::new();
    for item in &p.items {
        let ItemKind::Def(name, _) = &item.kind else {
            continue;
        };
        pending.push(&env.defs[name]);
        while let Some(t) = pending.pop() {
            t.children(|child| pending.push(child));
            let Lam(id, _, body) = t else { continue };
            total += 1;
            let strict = m.predict(*id, body, &None).unwrap() == Hint::Demanded;
            assert_eq!(strict, shape(*id, body, 0) == Shape::Direct);
            // Independent occurrence scan for the census only; not in the
            // bounded predictor. Absence rules out demand, not vice versa.
            if !body.free(*id) {
                assert!(!strict);
                absent += 1;
            } else if strict {
                known += 1;
            } else if matches!(&**body, Lam(..)) {
                nested += 1;
            } else if matches!(body.split().0, Const(_)) {
                global += 1;
            }
        }
    }
    assert!(total > 0 && m.probes <= LOOKAHEAD * total);
    eprintln!(
        "lambdas={total} absent={absent} known={known} under_lambda={nested} global_head={global} other={} probes={}",
        total - absent - known - nested - global,
        m.probes
    );
    Ok(())
}

#[test]
fn refresh_waits_for_a_completed_capture() {
    let env = fixture();
    let live = Cell::new(0);
    for (callee, answer, final_hint) in [("take", 9, Hint::Demanded), ("skip", 4, Hint::Unknown)] {
        let term = c("twice").app(c(callee));
        let mut m = Experiment::strategy(&env, &live, Demand::Refresh);
        let Value::Function(g) = m.eval(&term, &None).unwrap() else {
            panic!()
        };
        assert_eq!(m.delays(&g), Ok(true));
        assert_eq!((m.forces, g.hint.get()), (0, Hint::Retry));
        // Using the closure, not predicting its demand, forces the callee.
        assert!(
            matches!(m.apply(Value::Function(g.clone()), Value::Number(9)),
            Ok(Value::Number(n)) if n == answer)
        );
        let forces = m.forces;
        assert!(forces > 0);
        m.work = Meter::new(2);
        assert_eq!(m.delays(&g), Err(Stop::WorkLimit));
        assert_eq!(g.hint.get(), Hint::Retry);
        m.work = Meter::new(LOOKAHEAD);
        assert_eq!(m.delays(&g), Ok(final_hint != Hint::Demanded));
        assert_eq!(g.hint.get(), final_hint);
        // A stable answer shouldn't need a second probe.
        m.work = Meter::new(0);
        assert_eq!(m.delays(&g), Ok(final_hint != Hint::Demanded));
        assert_eq!(m.forces, forces);
        drop(g);
        assert_eq!((live.get(), m.heap.live()), (0, 0));
    }
}
