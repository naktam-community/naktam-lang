//! Differential probe, not an alternative proof checker. Only compare operands
//! whose common type has already been checked by the ordinary kernel.
use super::*;

pub(super) const COMPARISON_LIMIT: usize = 4096;
pub(super) const DEPTH_LIMIT: usize = 96;

impl<'a> Experiment<'a> {
    // Tokens belong to this experiment, not the source binder namespace.
    // Do not recycle them when leaving a binder: a cache may outlive it.
    pub(super) fn fresh(&mut self) -> Value<'a> {
        let token = self.next_rigid;
        self.next_rigid += 1;
        Value::from_atom(Atom::Rigid(token))
    }

    pub(super) fn compare(&mut self, a: &'a Term, b: &'a Term) -> Outcome<bool> {
        let left = self.eval(a, &None)?;
        let right = self.eval(b, &None)?;
        self.same(&left, &right, 0)
    }

    fn same(&mut self, a: &Value<'a>, b: &Value<'a>, depth: usize) -> Outcome<bool> {
        if depth >= DEPTH_LIMIT || self.comparisons >= COMPARISON_LIMIT {
            return Err(Stop::ComparisonLimit);
        }
        self.work.visit()?;
        self.comparisons += 1;
        match (a, b) {
            (Value::Number(x), Value::Number(y)) => Ok(x == y),
            (Value::Shift(i, x), Value::Shift(j, y)) => Ok(i == j && self.same(x, y, depth + 1)?),
            (Value::Function(_), Value::Function(_)) => {
                let x = self.fresh();
                let left = self.apply(a.clone(), x.clone())?;
                let right = self.apply(b.clone(), x)?;
                self.same(&left, &right, depth + 1)
            }
            (Value::Product(m, x, p), Value::Product(n, y, q)) => {
                if m != n || !self.same(x, y, depth + 1)? {
                    return Ok(false);
                }
                let z = self.fresh();
                let left = self.enter(p, Operand::Ready(z.clone()))?;
                let right = self.enter(q, Operand::Ready(z))?;
                self.same(&left, &right, depth + 1)
            }
            (Value::Spine(h, xs), Value::Spine(k, ys)) => {
                if h != k || xs.len() != ys.len() {
                    return Ok(false);
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    if !self.same(x, y, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // No eta rule: a neutral function isn't a lambda.
            _ => Ok(false),
        }
    }
}

fn pi(mode: Mode, id: Id, a: Term, b: Term) -> Term {
    Pi(mode, id, "x".into(), Box::new(a), Box::new(b))
}

// Each label is an expected equivalence class. Check the entire matrix,
// including both orientations of every negative case. A malformed goal is
// a fixture error, not a successful rejection of false evidence.
fn matrix(env: &Environment, ty: Term, cases: &[(u8, Term)]) -> usize {
    let mut kernel = naktam_kernel::Kernel::new(env, env.globals.clone());
    let live = Cell::new(0);
    for (i, left) in cases {
        for (j, right) in cases {
            let goal = call("=", [ty.clone(), left.clone(), right.clone()]);
            assert!(goal.closed(), "{goal}");
            kernel.reserve(highest(&goal)).unwrap();
            kernel
                .classifier(&goal)
                .unwrap_or_else(|e| panic!("{goal}: {e}"));
            let proof = kernel.check(&c("#proof"), &goal).is_ok();
            assert_eq!(proof, i == j, "kernel: {goal}");
            let mut plain = Experiment::new(env, &live, false);
            assert_eq!(plain.compare(left, right), Ok(proof), "{goal}");
            assert_eq!(live.get(), 0);
            work::check_boundary(env, left, right, proof, plain.work.spent);
            demand::check(env, left, right, proof);
            stack::check(env, left, right, proof);
            for memo in [false, true] {
                memory::check_limits(env, left, right, proof, Demand::Strict, memo);
            }
        }
    }
    cases.len().pow(2)
}

#[test]
fn open_comparison_matches_replayed_equations() {
    let env = fixture();
    let nat = || c("Nat");
    let unary = || arrow(nat(), nat());
    let mut count = matrix(
        &env,
        unary(),
        &[
            (0, lam(1, var(1))),
            (0, lam(2, lam(3, var(3)).app(var(2)))),
            (0, c("repeat4")),
            (1, lam(1, lit(4))),
            (2, c("left")),
            (2, lam(2, lit(7))),
            (3, c("right")),
            (4, lam(1, c(SUCC).app(var(1)))),
            (4, c("change0")),
            (5, c("change1")),
            (6, c(SUCC)),
        ],
    );
    // Same display names, swapped binder IDs, and a captured outer local.
    count += matrix(
        &env,
        arrow(nat(), unary()),
        &[
            (0, c("keep")),
            (0, lam(1, lam(2, var(1)))),
            (0, lam(2, c("keep").app(var(2)))),
            (1, lam(2, lam(1, var(1)))),
            (1, lam(1, lam(2, var(2)))),
            (2, lam(1, lam(2, lit(0)))),
        ],
    );
    // A neutral application must remember both the rigid head and its spine.
    count += matrix(
        &env,
        arrow(unary(), unary()),
        &[
            (0, lam(1, var(1))),
            (1, c("once")),
            (1, lam(2, lam(1, var(2).app(var(1))))),
            (2, c("twice")),
            (3, lam(1, lam(2, var(1).app(lit(0))))),
        ],
    );
    let choose = |i| lam(1, lam(2, var(i).app(lit(0))));
    count += matrix(
        &env,
        arrow(unary(), arrow(unary(), nat())),
        &[(0, choose(1)), (1, choose(2))],
    );
    let family = |i, j, result| {
        pi(
            Mode::Explicit,
            i,
            c("Type"),
            pi(Mode::Explicit, j, var(i), result),
        )
    };
    count += matrix(
        &env,
        c("#Kind"),
        &[
            (0, family(1, 2, var(1))),
            (0, family(2, 1, var(2))),
            (1, family(1, 2, nat())),
            (2, pi(Mode::Implicit, 1, c("Type"), arrow(var(1), var(1)))),
            (3, pi(Mode::Explicit, 1, c("Type"), arrow(nat(), var(1)))),
        ],
    );
    let eq = |x, y| call("=", [nat(), x, y]);
    let prop = |id, rhs| pi(Mode::Explicit, id, nat(), eq(var(id), rhs));
    count += matrix(
        &env,
        c("Prop"),
        &[
            (0, prop(1, var(1))),
            (0, prop(2, c("repeat1").app(var(2)))),
            (1, prop(2, lit(0))),
            (2, prop(2, lit(1))),
        ],
    );
    eprintln!("{count} open comparisons, with and without memoization");
}

#[test]
fn stuck_recursors_retain_handlers_scrutinees_and_trailing_arguments() {
    let env = fixture();
    let nat = || c("Nat");
    let unary = || arrow(nat(), nat());
    let stuck = |i, base, step, arg| {
        lam(
            i,
            call("recNat", [lam(7, unary()), base, lam(5, step), var(i), arg]),
        )
    };
    let id = || lam(3, var(3));
    let mut count = matrix(
        &env,
        unary(),
        &[
            (0, stuck(1, id(), c("once"), lit(4))),
            (
                0,
                stuck(2, lam(4, var(4)), c("once"), lam(3, var(3)).app(lit(4))),
            ),
            (1, stuck(1, id(), c("twice"), lit(4))),
            (2, stuck(1, c("left"), c("once"), lit(4))),
            (3, stuck(1, id(), c("once"), lit(5))),
            (4, lam(1, lit(4))),
        ],
    );
    let fold = |i| {
        lam(
            1,
            lam(
                2,
                call(
                    "foldNat",
                    [c("Nat"), lit(0), lam(3, lam(4, var(3))), var(i)],
                ),
            ),
        )
    };
    count += matrix(&env, arrow(nat(), unary()), &[(0, fold(1)), (1, fold(2))]);
    eprintln!("{count} stuck comparisons, with and without memoization");
}

#[test]
fn compare_folds_without_readback() {
    let env = fixture();
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let ty = arrow(c("Nat"), c("Nat"));
    let live = Cell::new(0);
    let id = lam(1, var(1));
    // Agrees with identity at the closed sample used by closure_costs.
    let four = lam(1, lit(4));
    kernel.reserve(1).unwrap();
    for rhs in [&id, &four] {
        kernel.check(rhs, &ty).unwrap();
    }
    eprintln!("case depth memo beta hits peak comparisons");
    for name in ["repeat", "change"] {
        for n in DEPTHS {
            let fold = c(&format!("{name}{n}"));
            // Check the type of the already replayed definition, not a deep proof.
            kernel.check(&fold, &ty).unwrap();
            let repeat = name == "repeat";
            for memo in [false, true] {
                let mut m = Experiment::new(&env, &live, memo);
                assert_eq!(m.compare(&fold, &id), Ok(repeat));
                eprintln!(
                    "{name} {n} {memo} {} {} {} {}",
                    m.beta, m.hits, m.peak, m.comparisons
                );
                let calls = if memo && repeat { n + 1 } else { (2 << n) - 1 };
                assert_eq!(m.beta, 3 + 2 * n + calls + 1);
                assert_eq!(m.hits, if memo && repeat { n } else { 0 });
                assert_eq!(m.comparisons, 2);
                assert!(m.peak <= 2 * n + 3);
                assert_eq!(live.get(), 0);

                if n == MAX_DEPTH as usize {
                    for rhs in [&id, &four] {
                        let mut bounded = Experiment::new(&env, &live, memo);
                        bounded.beta_limit = 4096;
                        let expected = if memo && repeat {
                            Ok(rhs == &id)
                        } else {
                            Err(Stop::BetaLimit)
                        };
                        assert_eq!(bounded.compare(&fold, rhs), expected);
                        assert_eq!(live.get(), 0);
                    }
                }
            }
        }
    }
}

#[test]
fn incomplete_comparisons_are_not_decisions() {
    let env = fixture();
    let live = Cell::new(0);
    let id = lam(1, var(1));
    let four = lam(1, lit(4));
    for rhs in [&id, &four] {
        let mut m = Experiment::new(&env, &live, true);
        m.comparisons = COMPARISON_LIMIT - 1;
        assert_eq!(m.compare(&id, rhs), Err(Stop::ComparisonLimit));
        assert_eq!(m.comparisons, COMPARISON_LIMIT);
        assert_eq!(live.get(), 0);
        let mut m = Experiment::new(&env, &live, true);
        let a = m.eval(&id, &None).unwrap();
        let b = m.eval(rhs, &None).unwrap();
        assert_eq!(m.same(&a, &b, DEPTH_LIMIT - 1), Err(Stop::ComparisonLimit));
        assert_eq!(live.get(), 0);
    }

    // Both calls reduce in the kernel. Neither is a neutral recursor.
    let pred = |x| call("foldNat", [c("Nat"), lit(0), lam(2, lam(3, var(2))), x]);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    for (ty, lhs, rhs) in [
        (c("Nat"), pred(lit(MAX_DEPTH + 1)), lit(MAX_DEPTH)),
        (
            arrow(c("Nat"), c("Nat")),
            lam(1, pred(c(SUCC).app(var(1)))),
            id,
        ),
    ] {
        let goal = call("=", [ty, lhs.clone(), rhs.clone()]);
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        kernel.check(&c("#proof"), &goal).unwrap();
        let mut m = Experiment::new(&env, &live, true);
        assert_eq!(m.compare(&lhs, &rhs), Err(Stop::Unsupported));
        assert_eq!(live.get(), 0);
    }
}

#[test]
fn rigid_cache_keys_are_not_literals_or_applications() {
    let env = fixture();
    let live = Cell::new(0);
    let id = lam(1, var(1));
    let mut m = Experiment::new(&env, &live, true);
    let f = m.eval(&id, &None).unwrap();
    let x = m.fresh();
    let y = m.fresh();
    let zero = Value::Number(0);
    let app = m.apply(x.clone(), zero.clone()).unwrap();
    for arg in [zero, x.clone(), app.clone(), app, x, y] {
        let result = m.apply(f.clone(), arg.clone()).unwrap();
        assert_eq!(m.same(&result, &arg, 0), Ok(true));
    }
    // Only the second bare x hits. Applied heads cannot replace the entry.
    assert_eq!(m.hits, 1);
    assert_eq!(live.get(), 0);
}
