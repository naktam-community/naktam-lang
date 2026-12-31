//! Bounded, ordered execution of independent compiler work. The calling thread
//! participates. Nested requests use the same non-blocking budget, so a worker
//! never waits for a permit held by its parent. No scheduler for Nix builds.
use std::{
    sync::{
        Mutex, OnceLock,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    thread,
};

struct Budget(AtomicUsize);
struct Permit<'a>(&'a Budget);
impl Drop for Permit<'_> {
    fn drop(&mut self) {
        self.0.0.fetch_add(1, Relaxed);
    }
}

fn budget() -> &'static Budget {
    static EXTRA: OnceLock<Budget> = OnceLock::new();
    EXTRA.get_or_init(|| {
        // Each checker owns its own database, terms and replay state.
        let cpus = thread::available_parallelism().map_or(1, usize::from);
        Budget(AtomicUsize::new(cpus.min(4) - 1))
    })
}

/// Advisory width for deciding whether to prepare costly worker snapshots.
/// A racing caller may take a permit; map still honors the shared ceiling.
pub fn width() -> usize {
    budget().0.load(Relaxed) + 1
}

/// Results (including errors) always follow input order, not completion order.
pub fn map<T: Send, R: Send>(items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    budget().map(items, f)
}

impl Budget {
    fn acquire(&self) -> Option<Permit<'_>> {
        self.0
            .try_update(Relaxed, Relaxed, |n| n.checked_sub(1))
            .ok()
            .map(|_| Permit(self))
    }

    fn map<T: Send, R: Send>(&self, items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
        let len = items.len();
        if len < 2 || self.0.load(Relaxed) == 0 {
            return items.into_iter().map(f).collect();
        }
        let queue = Mutex::new(items.into_iter().enumerate());
        let work = || {
            let mut results = Vec::new();
            loop {
                let Some((index, item)) = queue.lock().unwrap().next() else {
                    break;
                };
                results.push((index, f(item)));
            }
            results
        };
        thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 1..len {
                let Some(permit) = self.acquire() else { break };
                // Match the CLI's stack headroom for recursive elaboration.
                let worker = thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(scope, crate::timings::inherit(work));
                let Ok(worker) = worker else { break }; // caller drains the queue
                workers.push((worker, permit));
            }
            let mut results = work();
            for (worker, _permit) in workers {
                results.extend(
                    worker
                        .join()
                        .unwrap_or_else(|e| std::panic::resume_unwind(e)),
                );
            }
            results.sort_unstable_by_key(|(index, _)| *index);
            results.into_iter().map(|(_, result)| result).collect()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    #[test]
    fn bounded_nested_work_and_ordered_results() {
        let budget = Budget(AtomicUsize::new(1));
        let barrier = Barrier::new(2);
        let results = budget.map(vec![0, 1, 2, 3], |index| {
            if index < 2 {
                barrier.wait();
            }
            let id = thread::current().id();
            let nested = budget.map(vec![0, 1], |_| thread::current().id());
            assert_eq!(nested, [id, id]);
            (index, id)
        });
        assert_ne!(results[0].1, results[1].1);
        assert_eq!(
            results.iter().map(|r| r.0).collect::<Vec<_>>(),
            [0, 1, 2, 3]
        );
        assert_eq!(budget.0.load(Relaxed), 1);
    }

    #[test]
    fn single_cpu_uses_caller_only() {
        let caller = thread::current().id();
        let budget = Budget(AtomicUsize::new(0));
        assert_eq!(
            budget.map(vec![1, 2], |_| thread::current().id()),
            [caller; 2]
        );
    }
}
