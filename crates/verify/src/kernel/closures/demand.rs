//! Test-only call-by-name and call-by-need for lambda operands. Neutrals,
//! products and the bounded recursor still take evaluated arguments.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Demand {
    Strict,
    Leaf,
    Name,
    Need,
    Selective,
    Refresh,
}
use Demand::*;

impl<'a> Experiment<'a> {
    pub(super) fn delays(&mut self, f: &Closure<'a>) -> Outcome<bool> {
        Ok(match self.demand {
            Strict => false,
            // Constant-time control: no unmetered occurrence traversal.
            Leaf => {
                matches!(f.body, Nat(_) | Const(_)) || matches!(f.body, Local(i, _) if *i != f.id)
            }
            Name | Need => true,
            Selective | Refresh => {
                if f.hint.get() == Hint::Retry {
                    // Never publish an incomplete prediction on exhaustion.
                    f.hint.set(self.predict(f.id, f.body, &f.scope)?);
                }
                f.hint.get() != Hint::Demanded
            }
        })
    }
}

pub(super) enum Operand<'a> {
    Ready(Value<'a>),
    Deferred(Shared<RefCell<Delay<'a>>>),
}

pub(super) enum Delay<'a> {
    Pending(&'a Term, Scope<'a>),
    Done {
        value: Value<'a>,
        work: usize,
        beta: usize,
        depth: usize,
    },
}

pub(super) enum Force<'a> {
    Ready(Value<'a>),
    Eval(&'a Term, Scope<'a>, Option<Update<'a>>),
}

// On the recursive machine this lives on the host stack. On the iterative
// machine it is an explicit continuation, only needed for call-by-need.
pub(super) struct Update<'a> {
    cell: Shared<RefCell<Delay<'a>>>,
    before: usize,
    beta: usize,
    base: usize,
    outer: usize,
}

impl<'a> Update<'a> {
    // Only meaningful after releasing the lookup scope. Many owners of a
    // single binding share its *one* strong reference to a delayed operand.
    pub(super) fn unobserved(&self) -> bool {
        std::rc::Rc::strong_count(&self.cell) == 1
    }

    pub(super) fn finish(self, m: &mut Experiment<'a>, result: Option<&Value<'a>>) {
        let depth = m.deepest - self.base;
        m.deepest = m.deepest.max(self.outer);
        // Only a successful force publishes. The result was evaluated in
        // the pre-binding environment, not the current scope.
        if let Some(value) = result {
            *self.cell.borrow_mut() = Delay::Done {
                value: value.clone(),
                work: m.work.spent - self.before,
                beta: m.beta - self.beta,
                depth,
            };
        }
    }
}

impl<'a> Experiment<'a> {
    pub(super) fn strategy(env: &'a Environment, live: &'a Cell<usize>, demand: Demand) -> Self {
        // Don't combine argument sharing with the separate call-result cache.
        Self {
            demand,
            ..Self::new(env, live, false)
        }
    }

    pub(super) fn suspend(&self, term: &'a Term, caller: &Scope<'a>) -> Outcome<Operand<'a>> {
        // The operand is *outside* its binder. Its environment can only
        // reach older bindings, never the binding about to receive this cell.
        // Bound the lookahead even for a very wide application. A local in
        // any position, including the head, still needs the caller.
        let leaf = |x: &Term| matches!(x, Const(_) | Nat(_));
        let independent = leaf(term)
            || matches!(term, App(f, xs) if xs.len() <= 4 && leaf(f) && xs.iter().all(leaf));
        let scope = if self.trim_leaf && independent {
            None
        } else {
            caller.clone()
        };
        Ok(Operand::Deferred(
            self.heap.alloc(RefCell::new(Delay::Pending(term, scope)))?,
        ))
    }

    pub(super) fn force(&mut self, operand: &Operand<'a>) -> Outcome<Value<'a>> {
        match self.begin_force(operand, self.eval_depth, EVAL_DEPTH)? {
            Force::Ready(v) => Ok(v),
            Force::Eval(term, scope, update) => {
                let result = self.eval(term, &scope);
                if let Some(u) = update {
                    u.finish(self, result.as_ref().ok());
                }
                result
            }
        }
    }

    pub(super) fn begin_force(
        &mut self,
        operand: &Operand<'a>,
        base: usize,
        limit: usize,
    ) -> Outcome<Force<'a>> {
        let cell = match operand {
            Operand::Ready(v) => return Ok(Force::Ready(v.clone())),
            Operand::Deferred(cell) => cell,
        };
        let (term, scope) = match &*cell.borrow() {
            Delay::Pending(term, scope) => (*term, scope.clone()),
            Delay::Done {
                value,
                work,
                beta,
                depth,
            } => {
                // A replayed force counts the entire logical subtree, even
                // when it contains hits of its own. Depth is relative to the
                // forcing site, not the depth of the first use.
                if *depth > limit - base {
                    return Err(Stop::EvalDepth);
                }
                if *beta > self.beta_limit - self.beta {
                    return Err(Stop::BetaLimit);
                }
                self.work.charge(*work)?;
                self.beta += beta;
                self.deepest = self.deepest.max(base + depth);
                self.reused += 1;
                return Ok(Force::Ready(value.clone()));
            }
        };
        self.forces += 1;
        let update = matches!(self.demand, Need | Selective | Refresh).then(|| Update {
            cell: cell.clone(),
            before: self.work.spent,
            beta: self.beta,
            base,
            outer: std::mem::replace(&mut self.deepest, base),
        });
        Ok(Force::Eval(term, scope, update))
    }
}

pub(super) fn check(env: &Environment, lhs: &Term, rhs: &Term, answer: bool) {
    let live = Cell::new(0);
    let mut name = Experiment::strategy(env, &live, Name);
    assert_eq!(name.compare(lhs, rhs), Ok(answer), "{lhs} vs {rhs}");
    assert_eq!((live.get(), name.heap.live()), (0, 0));
    for demand in [Leaf, Name, Need, Selective, Refresh] {
        memory::check_limits(env, lhs, rhs, answer, demand, false);
    }
    for demand in [Name, Need] {
        for limit in [name.work.spent, name.work.spent - 1] {
            let mut m = Experiment::strategy(env, &live, demand);
            m.work = Meter::new(limit);
            let expected = if limit == name.work.spent {
                Ok(answer)
            } else {
                Err(Stop::WorkLimit)
            };
            assert_eq!(m.compare(lhs, rhs), expected, "{lhs} vs {rhs}, {demand:?}");
            assert_eq!(m.work.spent, limit);
            if limit == name.work.spent {
                assert_eq!((m.beta, m.deepest), (name.beta, name.deepest));
            }
            assert_eq!((live.get(), m.heap.live(), m.eval_depth), (0, 0, 0));
        }
    }
}

#[test]
fn forcing_costs() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let live = Cell::new(0);
    let four = lit(4);
    let equality = |x: Term| call("=", [c("Nat"), x.clone(), x]);
    // One application, two uses in the resulting proposition.
    let duplicate = lam(1, equality(var(1)));
    for (case, ty, lhs, rhs) in [
        (
            "discard",
            c("Nat"),
            c("skip").app(c("repeat14").app(lit(4))),
            lit(4),
        ),
        (
            "duplicate",
            c("Prop"),
            duplicate.app(c("linear14").app(lit(4))),
            equality(four),
        ),
        (
            "function",
            c("Nat"),
            call("twice", [c("linear14"), lit(4)]),
            lit(4),
        ),
        (
            "shallow",
            c("Nat"),
            c("take").app(c("repeat8").app(lit(4))),
            lit(4),
        ),
        (
            "deep",
            c("Nat"),
            c("take").app(c("repeat12").app(lit(4))),
            lit(4),
        ),
    ] {
        let goal = call("=", [ty, lhs.clone(), rhs.clone()]);
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        let proof = kernel.check(&c("#proof"), &goal).is_ok();
        eprintln!("case={case} kernel={proof}");
        assert_eq!(proof, case != "deep");
        let mut uncached = None;
        for demand in [Strict, Leaf, Name, Need] {
            let mut m = Experiment::strategy(&env, &live, demand);
            let result = m.compare(&lhs, &rhs);
            eprintln!(
                "{demand:?} {result:?} spent={} visits={} forces={} hits={} depth={} bytes={:?}",
                m.work.spent,
                m.work.visits,
                m.forces,
                m.reused,
                m.deepest,
                m.heap.costs()
            );
            assert_eq!((live.get(), m.heap.live(), m.eval_depth), (0, 0, 0));
            if matches!(case, "shallow" | "deep") && matches!(demand, Name | Need) {
                assert_eq!(result, Err(Stop::EvalDepth));
                assert_eq!(m.deepest, EVAL_DEPTH);
                continue;
            }
            assert_eq!(result, Ok(true));
            if case == "discard" && demand != Strict {
                assert_eq!((m.forces, m.work.spent), (0, 7));
            }
            if matches!(case, "duplicate" | "function") {
                if demand == Name {
                    uncached = Some((m.work.spent, m.heap.costs().1));
                } else if demand == Need {
                    let (spent, total) = uncached.unwrap();
                    assert_eq!((m.reused, m.work.spent), (1, spent));
                    assert!(m.work.visits < spent && m.heap.costs().1 < total);
                    check(&env, &lhs, &rhs, proof);
                }
            }
            if demand == Leaf {
                let mut capped = Experiment::strategy(&env, &live, Leaf);
                capped.work = Meter::new(4096);
                let expected = if proof {
                    Ok(true)
                } else {
                    Err(Stop::WorkLimit)
                };
                assert_eq!(capped.compare(&lhs, &rhs), expected);
                assert_eq!((live.get(), capped.heap.live()), (0, 0));
            }
        }
    }
}

#[test]
fn failed_forces_stay_pending_and_hits_respect_all_logical_limits() {
    let env = fixture();
    let live = Cell::new(0);
    let term = c("take").app(lit(4));
    let mut m = Experiment::strategy(&env, &live, Need);
    let arg = m.suspend(&term, &None).unwrap();
    m.work = Meter::new(2);
    assert!(matches!(m.force(&arg), Err(Stop::WorkLimit)));
    assert_eq!((m.eval_depth, m.reused, live.get()), (0, 0, 0));
    m.work = Meter::new(100);
    assert!(matches!(m.force(&arg), Ok(Value::Number(4))));
    // The failed outer force, the successful retry and its nested literal.
    assert_eq!((m.forces, m.reused, m.beta), (3, 0, 1));
    let cost = m.work.spent;
    m.work = Meter::new(cost - 1);
    assert!(matches!(m.force(&arg), Err(Stop::WorkLimit)));
    m.work = Meter::new(cost);
    m.beta_limit = 1;
    assert!(matches!(m.force(&arg), Err(Stop::BetaLimit)));
    m.beta_limit = 2;
    let depth = m.deepest;
    m.eval_depth = EVAL_DEPTH - depth + 1;
    assert!(matches!(m.force(&arg), Err(Stop::EvalDepth)));
    assert_eq!(m.reused, 0);
    m.eval_depth -= 1;
    assert!(matches!(m.force(&arg), Ok(Value::Number(4))));
    assert_eq!((m.reused, m.beta, m.deepest), (1, 2, EVAL_DEPTH));
    assert_eq!((m.work.spent, m.work.visits), (cost, 0));
    drop(arg);
    assert_eq!((live.get(), m.heap.live()), (0, 0));
}

#[test]
fn trimming_and_updating_release_a_suspended_caller_at_different_times() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let live = Cell::new(0);
    for n in [0, 8, 32] {
        // The global keep cannot capture the block itself. Its operand can.
        let term = memory::block(n, c("keep").app(c("take").app(lit(7))));
        kernel.reserve(highest(&term)).unwrap();
        kernel.check(&term, &arrow(c("Nat"), c("Nat"))).unwrap();
        for (demand, trim) in [
            (Strict, true),
            (Leaf, true),
            (Name, false),
            (Need, false),
            (Name, true),
            (Need, true),
        ] {
            let mut m = Experiment::strategy(&env, &live, demand);
            m.trim_leaf = trim;
            let f = m.eval(&term, &None).unwrap();
            let before = m.heap.live();
            let retained = if matches!(demand, Name | Need) && !trim {
                n as usize + 1
            } else {
                1
            };
            assert_eq!(live.get(), retained);
            for x in [8, 9] {
                assert!(matches!(
                    m.apply(f.clone(), Value::Number(x)),
                    Ok(Value::Number(7))
                ));
                assert_eq!(live.get(), if demand == Need { 1 } else { retained });
            }
            assert_eq!(m.reused, usize::from(demand == Need));
            eprintln!(
                "retention n={n} {demand:?} trim={trim} before={before} after={} peak={} total={}",
                m.heap.live(),
                m.heap.costs().0,
                m.heap.costs().1
            );
            if n > 0 && demand == Need && !trim {
                assert!(m.heap.live() < before);
            } else {
                assert_eq!(before, m.heap.live());
            }
            drop(f);
            assert_eq!((live.get(), m.heap.live()), (0, 0));
        }
    }
}

#[test]
fn discarded_malformed_argument_still_fails_kernel_checking() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    // The comparison machine must never be used to type-check this term.
    let term = c("skip").app(c("False"));
    assert!(kernel.check(&term, &c("Nat")).is_err());
    let live = Cell::new(0);
    for demand in [Leaf, Name, Need, Selective, Refresh] {
        let mut m = Experiment::strategy(&env, &live, demand);
        assert!(matches!(m.eval(&term, &None), Ok(Value::Number(4))));
        assert_eq!((live.get(), m.heap.live(), m.forces), (0, 0, 0));
    }
}

#[test]
fn same_operand_syntax_keeps_distinct_callers_after_escape() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let live = Cell::new(0);
    // Both returned functions borrow the same operand syntax and binder ID.
    // One application needs an argument local, the other a head local.
    for (term, domain, args) in [
        (
            lam(1, c("keep").app(c("take").app(var(1)))),
            c("Nat"),
            [lit(7), lit(9)],
        ),
        (
            lam(1, c("keep").app(var(1).app(lit(4)))),
            arrow(c("Nat"), c("Nat")),
            [c("left"), c("right")],
        ),
    ] {
        let ty = arrow(domain, arrow(c("Nat"), c("Nat")));
        kernel.reserve(highest(&term)).unwrap();
        kernel.check(&term, &ty).unwrap();
        for demand in [Name, Need] {
            let mut m = Experiment::strategy(&env, &live, demand);
            let f = m.eval(&term, &None).unwrap();
            let [left, right] = args.each_ref().map(|x| {
                let v = m.eval(x, &None).unwrap();
                m.apply(f.clone(), v).unwrap()
            });
            for (g, expected) in [(left.clone(), 7), (right.clone(), 9), (left, 7), (right, 9)] {
                assert!(
                    matches!(m.apply(g, Value::Number(42)), Ok(Value::Number(n)) if n == expected)
                );
            }
            assert_eq!(m.reused, if demand == Need { 2 } else { 0 });
            drop(f);
            assert_eq!((live.get(), m.heap.live()), (0, 0));
        }
    }
}
