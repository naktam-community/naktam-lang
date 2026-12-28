//! Logical work of the strict closure machine, not the kernel's reduction fuel.
use super::*;

pub(super) struct Meter {
    limit: usize,
    pub(super) spent: usize,
    pub(super) visits: usize,
}

impl Meter {
    pub(super) fn new(limit: usize) -> Self {
        Self {
            limit,
            spent: 0,
            visits: 0,
        }
    }

    // One visit per term, binding inspected, application, recursor iteration
    // or pair compared. A hit also pays for the body it didn't visit.
    pub(super) fn visit(&mut self) -> Outcome<()> {
        self.charge(1)?;
        self.visits += 1;
        Ok(())
    }

    pub(super) fn charge(&mut self, cost: usize) -> Outcome<()> {
        if cost > self.limit - self.spent {
            self.spent = self.limit;
            return Err(Stop::WorkLimit);
        }
        self.spent += cost;
        Ok(())
    }
}

// Use the uncached cost as an oracle for both cache settings. In particular,
// an exhausted negative comparison must not return Ok(false).
pub(super) fn check_boundary(env: &Environment, lhs: &Term, rhs: &Term, equal: bool, cost: usize) {
    let live = Cell::new(0);
    for memo in [false, true] {
        for limit in [0, cost / 2, cost - 1, cost] {
            let expected = if limit == cost {
                Ok(equal)
            } else {
                Err(Stop::WorkLimit)
            };
            let mut m = Experiment::new(env, &live, memo);
            m.work = Meter::new(limit);
            assert_eq!(
                m.compare(lhs, rhs),
                expected,
                "{lhs} vs {rhs}, memo={memo}, limit={limit}"
            );
            assert_eq!(m.work.spent, limit);
            assert_eq!(m.heap.live(), 0);
            assert_eq!(m.eval_depth, 0);
            assert_eq!(live.get(), 0);
        }
    }
}

#[test]
fn work_is_shared_across_operands_and_binders() {
    let env = fixture();
    let four = lit(4);
    // Neither inert leaves nor neutral applications get a free traversal.
    check_boundary(&env, &four, &lit(5), false, 3);
    check_boundary(&env, &c(SUCC).app(lit(3)), &four, true, 6);
    check_boundary(&env, &c("take").app(lit(4)), &four, true, 9);
    check_boundary(&env, &call("keep", [lit(4), lit(5)]), &four, true, 13);
    let ty = arrow(c("Nat"), c("Nat"));
    check_boundary(&env, &ty, &ty, true, 9);
    let neutral = lam(1, var(1).app(lit(4)));
    check_boundary(&env, &neutral, &neutral, true, 17);
    let rec = |n| {
        call(
            "recNat",
            [lam(1, c("Nat")), lit(4), lam(2, lam(3, var(3))), lit(n)],
        )
    };
    // Iteration, two applications, lambda, local and one lookup.
    check_boundary(&env, &rec(0), &four, true, 12);
    check_boundary(&env, &rec(1), &four, true, 18);

    let live = Cell::new(0);
    let mut m = Experiment::new(&env, &live, true);
    let nested = (0..EVAL_DEPTH).fold(lit(4), |t, _| t.annotated(c("Nat")));
    assert_eq!(m.compare(&nested, &four), Err(Stop::EvalDepth));
    assert_eq!((m.beta, m.eval_depth, m.work.spent), (0, 0, EVAL_DEPTH));
}

#[test]
fn a_cached_body_cannot_outrun_its_budget() {
    let env = fixture();
    let live = Cell::new(0);
    let term = lam(1, var(1));
    // Evaluate lambda once. Each call costs apply + local + lookup, even
    // when the second body is a hit. Stop *inside* that saved body.
    for limit in 4..=7 {
        let mut m = Experiment::new(&env, &live, true);
        m.work = Meter::new(limit);
        let f = m.eval(&term, &None).unwrap();
        m.apply(f.clone(), Value::Number(4)).unwrap();
        let result = m.apply(f, Value::Number(4));
        if limit == 7 {
            assert!(matches!(result, Ok(Value::Number(4))));
            assert_eq!((m.hits, m.work.visits), (1, 5));
        } else {
            assert!(matches!(result, Err(Stop::WorkLimit)));
            assert_eq!(m.hits, 0);
        }
        assert_eq!(m.work.spent, limit);
        assert_eq!(live.get(), 0);
    }
}

#[test]
fn compare_work_with_replayed_demand() {
    let env = fixture();
    let live = Cell::new(0);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    let four = lit(4);
    eprintln!("case depth proof visits cached_visits cached_beta");
    let mut run = |name: &str, n: usize, expected_proof: bool| {
        let operand = env.defs[&format!("repeat{n}")].clone().app(lit(4));
        let lhs = c(name).app(operand);
        let goal = call("=", [c("Nat"), lhs.clone(), four.clone()]);
        kernel.reserve(highest(&goal)).unwrap();
        kernel.classifier(&goal).unwrap();
        let proved = kernel.check(&c("#proof"), &goal).is_ok();
        let mut plain = Experiment::new(&env, &live, false);
        let mut cached = Experiment::new(&env, &live, true);
        assert_eq!(plain.compare(&lhs, &four), Ok(true));
        assert_eq!(cached.compare(&lhs, &four), Ok(true));
        eprintln!(
            "{name} {n} {proved} {} {} {}",
            plain.work.visits, cached.work.visits, cached.beta
        );
        assert_eq!(proved, expected_proof);
        assert_eq!(plain.work.spent, plain.work.visits);
        assert_eq!(cached.work.spent, plain.work.spent);
        assert_eq!(cached.hits, n);
        assert_eq!(live.get(), 0);
        check_boundary(&env, &lhs, &four, true, plain.work.spent);
        for memo in [false, true] {
            let mut m = Experiment::new(&env, &live, memo);
            m.work = Meter::new(4096);
            let expected = if n == 8 {
                Ok(true)
            } else {
                Err(Stop::WorkLimit)
            };
            assert_eq!(m.compare(&lhs, &four), expected);
            assert_eq!(live.get(), 0);
        }
        (plain.work.spent, cached.work.visits)
    };
    run("take", 8, true);
    run("skip", 8, true);
    run("skip", 12, true);
    // No single threshold on either count can reproduce these two judgments:
    // replay proves the *more* expensive one by not demanding the argument.
    let unproved = run("take", 12, false);
    let proved = run("skip", 14, true);
    assert!(proved.0 > unproved.0 && proved.1 > unproved.1);
}
