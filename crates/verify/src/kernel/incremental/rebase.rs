//! Preserve the order (not merely the distinctness) of surviving fresh IDs.
//! Scoping, inversion and ordered maps can observe that order. Never guess a
//! lost ID or rewrite an application while copying.
use super::*;
use std::cell::Cell;

// Test-only diagnostics for the incremental experiment. Rebase itself is only
// compiled in the verifier's white-box test module.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Stats {
    pub intervals: usize,
    pub extensions: usize,
    pub collected_nodes: usize,
    pub term_calls: usize,
    pub term_nanos: u128,
    pub rename_nodes: usize,
    pub id_calls: usize,
    pub interval_probes: usize,
}

#[derive(Default)]
pub(super) struct Rebase {
    intervals: Vec<Interval>,
    stats: Cell<Stats>,
}

struct Interval {
    start: Id,
    old: Id,
    new: Id,
    live: BTreeMap<Id, Id>,
}

impl Rebase {
    pub(super) fn stats(&self) -> Stats {
        let mut stats = self.stats.get();
        stats.intervals = self.intervals.len();
        stats
    }

    // The caller compares translated terms, including names and occurrences,
    // and invalidates readers of any difference before restoring more headers.
    // Failure leaves the map untouched so it can retry with the interface.
    pub(super) fn extend(
        &mut self,
        start: Id,
        old: Id,
        new: Id,
        terms: &[(&Term, &Term)],
    ) -> Option<()> {
        if self.cursor(old) == Some(new) {
            return Some(());
        }
        fn collect(t: &Term, start: Id, set: &mut BTreeSet<Id>, nodes: &mut usize) {
            *nodes += 1;
            if let Lam(i, ..) | Pi(_, i, ..) | Local(i, _) = t
                && *i > start
            {
                set.insert(*i);
            }
            t.children(|x| collect(x, start, set, nodes));
        }
        let new_start = self.cursor(start)?;
        let (mut a, mut b) = (BTreeSet::new(), BTreeSet::new());
        let mut nodes = 0;
        for (x, y) in terms {
            collect(x, start, &mut a, &mut nodes);
            collect(y, new_start, &mut b, &mut nodes);
        }
        let mut stats = self.stats.get();
        stats.extensions += 1;
        stats.collected_nodes += nodes;
        self.stats.set(stats);
        if old < start
            || new < new_start
            || a.len() != b.len()
            || a.last() > Some(&old)
            || b.last() > Some(&new)
        {
            return None;
        }
        self.intervals.push(Interval {
            start,
            old,
            new,
            live: a.into_iter().zip(b).collect(),
        });
        Some(())
    }

    // Only for the current or a later cursor. The last live binder in a
    // declaration need not be its last allocation.
    pub(super) fn cursor(&self, id: Id) -> Option<Id> {
        match self.intervals.last() {
            None => Some(id),
            Some(last) => last.new.checked_add(id.checked_sub(last.old)?),
        }
    }

    pub(super) fn id(&self, id: Id) -> Option<Id> {
        let mut low = 0;
        let mut high = self.intervals.len();
        let mut probes = 0;
        while low < high {
            probes += 1;
            let mid = low + (high - low) / 2;
            if self.intervals[mid].start < id {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        let mut stats = self.stats.get();
        stats.id_calls += 1;
        stats.interval_probes += probes;
        self.stats.set(stats);
        match self.intervals[..low].last() {
            None => Some(id),
            Some(change) if id <= change.old => change.live.get(&id).copied(),
            Some(change) => change.new.checked_add(id - change.old),
        }
    }

    pub(super) fn term(&self, t: &Term) -> Option<Term> {
        let start = std::time::Instant::now();
        let mut copy = t.clone();
        let renamed = if self.intervals.is_empty() {
            Some(())
        } else {
            self.rename(&mut copy)
        };
        let mut stats = self.stats.get();
        stats.term_calls += 1;
        stats.term_nanos += start.elapsed().as_nanos();
        self.stats.set(stats);
        renamed?;
        Some(copy)
    }

    fn rename(&self, t: &mut Term) -> Option<()> {
        let mut stats = self.stats.get();
        stats.rename_nodes += 1;
        self.stats.set(stats);
        match t {
            Local(i, name) | Lam(i, name, _) | Pi(_, i, name, ..) => {
                let new = self.id(*i)?;
                // Index inversion can generate names from IDs. Don't guess
                // whether a spelling came from the compiler or from source.
                if new != *i && name.starts_with('_') && name == &format!("_{i}") {
                    return None;
                }
                *i = new;
            }
            _ => (),
        }
        match t {
            Pi(_, _, _, a, b) | Ann(a, b) => {
                self.rename(a)?;
                self.rename(b)?;
            }
            Lam(_, _, b) => self.rename(b)?,
            App(f, args) => {
                self.rename(std::sync::Arc::make_mut(f))?;
                for x in args {
                    self.rename(x)?;
                }
            }
            List(xs) => {
                for x in xs {
                    self.rename(x)?;
                }
            }
            Const(_) | Text(_) | Nat(_) | Local(..) => (),
            Meta(_) | Certificate(_) | Case(..) => return None,
        }
        Some(())
    }
}
