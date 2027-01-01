//! Dynamic argument scheduling in the shared normalizer, not the closure
//! interpreter. A warm pass must still do the entire independent replay.
use super::*;
use naktam_kernel::testing::demand::{Counts, SHAPES, Shape::*, measure};
use naktam_kernel::testing::{with_batched_lists, with_copying_lists};

fn report(phase: &str, c: &Counts) {
    eprintln!(
        "{phase} lists={:?} after_beta={:?} built={:?}",
        c.lists, c.after_beta, c.constructed
    );
    assert!(c.after_beta.roots + c.constructed.roots <= c.lists.roots);
    assert!(c.after_beta.elements + c.constructed.elements <= c.lists.elements);
    let mut attributed = c.outside;
    eprintln!(
        "{phase} visits={} outside={} hidden={}",
        c.visits, c.outside, c.hidden
    );
    for shape in SHAPES {
        let row = &c.sites[shape as usize];
        assert!(row.skipped <= row.operands);
        assert!(row.visits >= row.operands - row.skipped);
        if matches!(shape, Direct | Supplied) {
            assert_eq!(row.skipped, 0);
        }
        attributed += row.visits;
        eprintln!("{phase} {shape:?} {row:?}");
    }
    assert_eq!(attributed, c.visits);
    let mut heads: Vec<_> = c.destinations().collect();
    let total = &c.sites[Global as usize];
    assert_eq!(
        heads.iter().map(|(_, t)| t.operands).sum::<usize>() + c.overflow,
        total.operands
    );
    if c.overflow == 0 {
        assert_eq!(
            heads.iter().map(|(_, t)| t.visits).sum::<usize>(),
            total.visits
        );
    }
    let forwarded = heads.iter().map(|(_, t)| t.forwarded).sum::<usize>();
    let visits = heads.iter().map(|(_, t)| t.forwarded_visits).sum::<usize>();
    eprintln!(
        "{phase} names={} overflow={} forwarded={forwarded} visits={visits}",
        heads.len(),
        c.overflow
    );
    heads.sort_by_key(|(_, t)| std::cmp::Reverse(t.visits));
    for (name, t) in heads.iter().take(6) {
        eprintln!("{phase} head={name} {t:?}");
    }
}

fn compare_lists(phase: &str, before: &Counts, after: &Counts) {
    let moved = &after.reused;
    assert_eq!(before.reused.roots, 0);
    assert_eq!(before.constructed.flat, moved.roots);
    assert_eq!(before.constructed.literals, moved.elements);
    assert_eq!(
        before.constructed.roots,
        after.constructed.roots + moved.roots
    );
    assert_eq!(before.after_beta, after.after_beta);
    // Only the second visit to the owned root and its literal children is gone.
    assert_eq!(before.visits, after.visits + moved.roots + moved.elements);
    eprintln!(
        "{phase} reuse roots={} elements={} visits={} -> {}",
        moved.roots, moved.elements, before.visits, after.visits
    );
}

fn compare_passes(p: &Program) -> [Counts; 3] {
    PRELUDE.with(|_| ()); // don't charge initial seed construction to the program
    let reference = {
        let mut session = Session::default();
        let (run, counts) = with_copying_lists(|| measure(|| session.check(p)));
        // Compare the copying proposal and executable against clean checking
        // with moves enabled, not merely another run of the copying control.
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        counts
    };
    let batched = {
        let mut session = Session::default();
        let (run, counts) = with_batched_lists(|| measure(|| session.check(p)));
        // Leave the experiment before independent clean elaboration and replay.
        agrees(&session, p, &run);
        assert!(run.result.is_ok());
        counts
    };
    let mut session = Session::default();
    let (first, [elab, replay, export]) = measure(|| session.check(p));
    agrees(&session, p, &first);
    assert!(first.result.is_ok());
    assert!(elab.visits > 0 && replay.visits > 0);
    for (((phase, counts), old), trial) in
        [("elab", &elab), ("replay", &replay), ("export", &export)]
            .into_iter()
            .zip(&reference)
            .zip(&batched)
    {
        report(phase, old);
        compare_lists(phase, old, counts);
        assert_eq!(counts.reused.roots, trial.reused.roots + trial.heads);
        assert_eq!(
            counts.reused.elements,
            trial.reused.elements + trial.heads + trial.shifts
        );
        if trial.batches == 0 {
            assert_eq!(trial, counts);
        }
        eprintln!(
            "{phase} batches={} heads={} shifts={} visits={} -> {}",
            trial.batches, trial.heads, trial.shifts, counts.visits, trial.visits
        );
    }
    let (warm, [unchanged, checked, exported]) = measure(|| session.check(p));
    agrees(&session, p, &warm);
    assert_eq!(warm.reused, p.items.len());
    assert_eq!(unchanged, Counts::default());
    assert_eq!(checked, replay);
    assert_eq!(exported, export);
    batched
}

fn cons_chain(n: usize) -> Term {
    (0..n).fold(List(vec![]), |tail, i| {
        call(
            naktam_core::compact::CONS,
            [c("Text"), Text(format!("item{i}")), tail],
        )
    })
}

#[test]
fn a_literal_chain_only_reduces_the_input_tail_once() {
    let env = Checker::default();
    let chain = cons_chain(32);
    let (expected, [before, ..]) = with_copying_lists(|| measure(|| env.nf(&chain)));
    let (actual, [after, ..]) = measure(|| env.nf(&chain));
    assert_eq!(actual, expected);
    let (batched, [trial, ..]) = with_batched_lists(|| measure(|| env.nf(&chain)));
    assert_eq!(batched, expected);
    assert_eq!(
        (trial.visits, trial.batches, trial.heads, trial.shifts),
        (1, 1, 32, 496)
    );
    compare_lists("chain", &before, &after);
    assert_eq!(after.reused.roots, 32);
    assert_eq!(after.reused.literals, 32 * 33 / 2);
    assert_eq!(after.lists.roots, 1);
    assert_eq!(after.lists.elements, 0);
    let List(items) = actual else { panic!() };
    assert_eq!(items.len(), 32);
    assert_eq!(items[0], Text("item31".into()));
    assert_eq!(items[31], Text("item0".into()));
}

#[test]
fn batching_the_prelude_alias_survives_clean_check_and_replay() {
    let program = bundled(
        "xs = listCons 1 (listCons 2 [3, 4])\np : xs === [1, 2, 3, 4]\np = Refl\nmain = xs\n",
    )
    .unwrap();
    let [elab, replay, _] = compare_passes(&program);
    assert!(elab.batches > 0 && replay.batches > 0);
    for phase in [elab, replay] {
        assert_eq!(phase.heads, 2 * phase.batches);
        assert_eq!(phase.shifts, 5 * phase.batches);
    }
}

#[test]
#[ignore = "paired list normalization timing; see docs/DEMAND.md"]
fn list_scale() {
    use std::hint::black_box;
    let env = Checker::default();
    for n in [8, 32, 64] {
        let chain = cons_chain(n);
        assert_eq!(env.nf(&chain), with_copying_lists(|| env.nf(&chain)));
        assert_eq!(env.nf(&chain), with_batched_lists(|| env.nf(&chain)));
        let run = || {
            let start = Instant::now();
            for _ in 0..256 {
                black_box(env.nf(black_box(&chain)));
            }
            start.elapsed().as_micros()
        };
        for i in 0..6 {
            let (copy, moved, batch) = if i % 2 == 0 {
                (with_copying_lists(run), run(), with_batched_lists(run))
            } else {
                let batch = with_batched_lists(run);
                let moved = run();
                (with_copying_lists(run), moved, batch)
            };
            eprintln!("list n={n} copy_us={copy} move_us={moved} batch_us={batch}");
        }
    }
}

#[test]
#[ignore = "set CENSUS_FILE and optionally CENSUS_LIBRARY=NAME=DIR; see docs/DEMAND.md"]
fn project() -> anyhow::Result<()> {
    compare_passes(&census::linked_project(|_| {})?);
    Ok(())
}

#[test]
fn observing_does_not_replace_replay() {
    compare_passes(
        &bundled("id : Nat -> Nat\nid = x => x\np : id 4 === 4\np = Refl\nmain = id 5\n").unwrap(),
    );
}

#[test]
fn operand_scopes_and_consumed_lambdas_are_distinct() {
    let env = Checker::default();
    let lam = |id, body| Lam(id, "x".into(), Box::new(body));
    let var = |id| Local(id, "x".into());
    let id = || lam(1, var(1));
    let four = Nat(4u32.into());
    // The inner input owns its own visit, not a second visit in the outer row.
    let term = lam(2, lam(3, var(2)))
        .app(id().app(four.clone()))
        .app(c("unused"));
    let (answer, [counters, replay, export]) = measure(|| env.nf(&term));
    assert_eq!(answer, four);
    assert_eq!(replay, Counts::default());
    assert_eq!(export, Counts::default());
    report("nested", &counters);
    let sites = &counters.sites;
    assert_eq!((counters.visits, counters.outside), (7, 3));
    assert_eq!(sites[Supplied as usize].visits, 3);
    assert_eq!(sites[Direct as usize].visits, 1);
    assert_eq!(sites[Other as usize].skipped, 1);
    assert_eq!(sites[Other as usize].betas, 1);

    // The first substitution exposes a demanding primitive in the next body.
    let apply = lam(2, lam(3, var(2).app(var(3))));
    let term = apply.app(c(naktam_core::compact::SUCC)).app(four.clone());
    let (answer, [after, ..]) = measure(|| env.nf(&term));
    assert_eq!(answer, env.nf(&term));
    assert_eq!(after.sites[Other as usize].operands, 1);
    assert_eq!(after.sites[Direct as usize].operands, 0);
    assert_eq!(after.sites[Direct as usize].betas, 1);

    // The second operand has no visible lambda until the first beta fires.
    let term = id().app(id()).app(four.clone());
    let (answer, [exposed, ..]) = measure(|| env.nf(&term));
    assert_eq!(answer, four);
    assert_eq!(exposed.hidden, 1);
    assert_eq!(exposed.sites[Direct as usize].operands, 1);
    assert_eq!(exposed.sites[Direct as usize].betas, 2);

    // Nested scopes with the same global destination have separate costs.
    let inner = lam(2, c("F").app(var(2))).app(four.clone());
    let outer = lam(3, c("F").app(c("G").app(var(3)))).app(inner);
    let (answer, [named, ..]) = measure(|| env.nf(&outer));
    assert_eq!(answer, env.nf(&outer));
    let (name, row) = named.destinations().next().unwrap();
    assert_eq!(name, "F");
    assert_eq!(
        (row.operands, row.forwarded, row.forwarded_visits),
        (2, 1, 1)
    );
    assert!(row.visits > row.forwarded_visits);
    report("named", &named);
}

#[test]
fn exact_list_copies_not_equal_siblings() {
    let env = Checker::default();
    let words = List(vec![Text("x".into()), Text("y".into())]);
    let param = Local(1, "xs".into());
    let body = call("F", [param.clone(), words.clone(), param]);
    let f = Lam(1, "xs".into(), Box::new(Lam(2, "z".into(), Box::new(body))));
    let term = f.app(words).app(c("unused"));
    let (result, [counters, ..]) = measure(|| env.nf(&term));
    assert_eq!(result, env.nf(&term));
    assert_eq!(counters.lists.roots, 4);
    assert_eq!(counters.after_beta.roots, 2);
    assert_eq!(counters.after_beta.literals, 4);
    assert_eq!(counters.constructed.roots, 0);
}
