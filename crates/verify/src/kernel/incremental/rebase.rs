//! Preserve the order (not merely the distinctness) of surviving fresh IDs.
//! Scoping, inversion and ordered maps can observe that order. Never guess a
//! lost ID or rewrite an application while copying.
use super::*;

// One interval per edit that changes the number of allocations. Between
// intervals every allocation, including a temporary, moves by the same delta.
#[derive(Default)]
pub(super) struct Rebase(Vec<Interval>);

struct Interval {
    start: Id,
    old: Id,
    new: Id,
    live: BTreeMap<Id, Id>,
}

impl Rebase {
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
        fn collect(t: &Term, start: Id, set: &mut BTreeSet<Id>) {
            if let Lam(i, ..) | Pi(_, i, ..) | Local(i, _) = t
                && *i > start
            {
                set.insert(*i);
            }
            t.children(|x| collect(x, start, set));
        }
        let new_start = self.cursor(start)?;
        let (mut a, mut b) = (BTreeSet::new(), BTreeSet::new());
        for (x, y) in terms {
            collect(x, start, &mut a);
            collect(y, new_start, &mut b);
        }
        if old < start
            || new < new_start
            || a.len() != b.len()
            || a.last() > Some(&old)
            || b.last() > Some(&new)
        {
            return None;
        }
        self.0.push(Interval {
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
        match self.0.last() {
            None => Some(id),
            Some(last) => last.new.checked_add(id.checked_sub(last.old)?),
        }
    }

    pub(super) fn id(&self, id: Id) -> Option<Id> {
        let n = self.0.partition_point(|change| change.start < id);
        match self.0[..n].last() {
            None => Some(id),
            Some(change) if id <= change.old => change.live.get(&id).copied(),
            Some(change) => change.new.checked_add(id - change.old),
        }
    }

    pub(super) fn term(&self, t: &Term) -> Option<Term> {
        let mut copy = t.clone();
        if !self.0.is_empty() {
            self.rename(&mut copy)?;
        }
        Some(copy)
    }

    fn rename(&self, t: &mut Term) -> Option<()> {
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
                self.rename(f)?;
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
