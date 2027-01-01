//! Application arguments are a persistent sequence. Only a unique copy can
//! be mutated. Equality and traversal observe the tree, never allocation IDs.
use super::{Id, Term};
use std::{
    fmt,
    ops::{Deref, DerefMut},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

#[derive(Clone, PartialEq, Eq)]
pub struct Spine<T>(Arc<Storage<T>>);

// A completed negative occurrence test belongs to the immutable *arguments*,
// not to their head or to a particular binder context. Never accept one from
// a caller. A new vector (including a detached clone) starts unknown.
struct Storage<T> {
    args: Vec<T>,
    absent: AtomicUsize,
}

impl<T> Storage<T> {
    fn new(args: Vec<T>) -> Self {
        Self {
            args,
            absent: AtomicUsize::new(0),
        }
    }
}

impl<T: Clone> Clone for Storage<T> {
    fn clone(&self) -> Self {
        Self::new(self.args.clone())
    }
}

impl<T: PartialEq> PartialEq for Storage<T> {
    fn eq(&self, other: &Self) -> bool {
        self.args == other.args
    }
}
impl<T: Eq> Eq for Storage<T> {}

impl<T: fmt::Debug> fmt::Debug for Spine<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.args.fmt(f)
    }
}

impl<T> From<Vec<T>> for Spine<T> {
    fn from(args: Vec<T>) -> Self {
        Self(Arc::new(Storage::new(args)))
    }
}

impl<T> FromIterator<T> for Spine<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        Self::from(Vec::from_iter(iter))
    }
}

impl<T> Deref for Spine<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0.args
    }
}

impl<T: Clone> DerefMut for Spine<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        let data = Arc::make_mut(&mut self.0);
        *data.absent.get_mut() = 0;
        &mut data.args
    }
}

impl<T: Clone> Spine<T> {
    pub fn into_vec(self) -> Vec<T> {
        Arc::unwrap_or_clone(self.0).args
    }
}

impl<T: Clone> IntoIterator for Spine<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<'a, T> IntoIterator for &'a Spine<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a mut Spine<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

// The scanner returns occurrences. Store their complement: a one proves
// absence. A saturated scan has no useful negatives and stays unknown.
const META: usize = 1 << (usize::BITS - 1);
const LOCAL_BITS: u32 = usize::BITS - 1;

fn bit(id: Id) -> usize {
    1 << (id % LOCAL_BITS)
}

impl Spine<Term> {
    // Consume summaries built by substitution, never scan just to fill one.
    pub(super) fn may_contain(&self, id: Id) -> bool {
        let bits = self.0.absent.load(Ordering::Relaxed);
        bits & bit(id) == 0
    }

    // Unlike a local bucket the meta bit is exact for any completed word.
    // A zero word (cold or saturated) still requires the full query.
    pub(super) fn metas(&self) -> bool {
        let bits = self.0.absent.load(Ordering::Relaxed);
        if bits == 0 {
            self.iter().any(Term::metas)
        } else {
            bits & META == 0
        }
    }

    fn support(&self, left: &mut usize) -> Option<usize> {
        // No separate payload is published. Concurrent readers can only
        // compute the same complete word or decline to fill this slot.
        let known = self.0.absent.load(Ordering::Relaxed);
        if known != 0 {
            return Some(!known);
        }
        let mut bits = 0;
        for arg in self {
            bits |= scan(arg, left)?;
        }
        self.0.absent.store(!bits, Ordering::Relaxed);
        Some(bits)
    }
}

// Include even shadowed locals. Substitution also collapses empty spines
// and flattens nested application heads, so reject either at any depth.
fn scan(t: &Term, left: &mut usize) -> Option<usize> {
    use Term::*;
    *left = left.checked_sub(1)?;
    Some(match t {
        Local(i, _) => bit(*i),
        App(f, xs) => {
            if xs.is_empty() || matches!(**f, App(..)) {
                return None;
            }
            scan(f, left)? | xs.support(left)?
        }
        Lam(_, _, b) => scan(b, left)?,
        Pi(_, _, _, a, b) | Ann(a, b) => scan(a, left)? | scan(b, left)?,
        List(xs) => xs
            .iter()
            .try_fold(0, |bits, x| Some(bits | scan(x, left)?))?,
        Case(_, arms) => arms
            .iter()
            .try_fold(0, |bits, (_, b)| Some(bits | scan(b, left)?))?,
        Meta(_) => META,
        Const(_) | Nat(_) | Text(_) | Certificate(_) => 0,
    })
}

impl Spine<Term> {
    /// A sufficient condition to retain every argument during substitution.
    /// Does not cover the application head. Collisions and incomplete scans
    /// fall back to ordinary substitution.
    pub fn unchanged_by_subst(&self, id: Id) -> bool {
        let mut left = 128;
        self.support(&mut left)
            .is_some_and(|bits| bits & bit(id) == 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{Term::*, c, call};

    fn args(t: &Term) -> &Spine<Term> {
        let App(_, xs) = t else { panic!() };
        xs
    }

    #[test]
    fn support_is_private_to_the_current_contents_not_the_allocation() {
        let make = || call("f", [c("g").app(c("v"))]);
        let source = make();
        let old = args(&source);
        assert!(old.unchanged_by_subst(7));
        let cold = make();
        assert_eq!(source, cold);
        assert_eq!(format!("{source:?}"), format!("{cold:?}"));
        let mut edited = old.clone();
        let App(_, nested) = &mut edited[0] else {
            unreachable!()
        };
        nested[0] = Local(7, "x".into());
        assert!(!edited.unchanged_by_subst(7));
        assert!(old.unchanged_by_subst(7));
        // Detaching is insufficient. Subsequent writes can be in place.
        assert!(edited.unchanged_by_subst(8));
        for arg in &mut edited {
            *arg = Local(8, "z".into());
        }
        assert!(!edited.unchanged_by_subst(8));
        assert!(edited.unchanged_by_subst(7));
        edited.extend([Local(7, "again".into())]);
        assert!(!edited.unchanged_by_subst(7));
        assert_eq!(old.clone().into_vec(), vec![c("g").app(c("v"))]);
    }

    #[test]
    fn support_never_publishes_a_prefix_or_a_malformed_subtree() {
        let late = call(
            "many",
            (0..128).map(|_| c("x")).chain([Local(9, "late".into())]),
        );
        for bad in [
            late,
            c("f").app(App(Box::new(c("x")), vec![].into())),
            c("f").app(App(Box::new(c("x").app(c("a"))), vec![c("b")].into())),
        ] {
            for _ in 0..2 {
                assert!(!args(&bad).unchanged_by_subst(9));
                assert_eq!(args(&bad).0.absent.load(Ordering::Relaxed), 0);
            }
        }
    }

    #[test]
    fn saturated_support_and_meta_edits_never_hide_occurrences() {
        let mut t = call(
            "many",
            (0..LOCAL_BITS)
                .map(|id| Local(id, "x".into()))
                .chain([Meta(7)]),
        );
        let xs = args(&t);
        assert_eq!(xs.support(&mut 128), Some(usize::MAX));
        // No usable negative information. Query the actual children.
        assert_eq!(xs.0.absent.load(Ordering::Relaxed), 0);
        assert!(t.metas());
        assert!(t.free(0));
        assert!(!t.free(LOCAL_BITS));
        let App(_, xs) = &mut t else { unreachable!() };
        *xs.last_mut().unwrap() = Certificate(7);
        assert_eq!(xs.support(&mut 128), Some(!META));
        assert!(!t.metas());
        let original = t.clone();
        let App(_, xs) = &mut t else { unreachable!() };
        xs[0] = Meta(0);
        assert!(t.metas());
        assert!(!t.free(0));
        assert!(!original.metas());
        assert!(original.free(0));
        assert!(args(&t).unchanged_by_subst(0));
        assert!(t.metas());
        // A second mutation with no alias must also clear cached state.
        let App(_, xs) = &mut t else { unreachable!() };
        xs[0] = Local(0, "zero".into());
        assert!(!t.metas());
        assert!(t.free(0));
    }

    #[test]
    fn concurrent_scans_cover_shadowed_and_colliding_ids() {
        let term = call(
            "f",
            [
                Lam(7, "x".into(), Box::new(Local(7, "x".into()))),
                Local(Id::MAX, "top".into()),
            ],
        );
        let xs = args(&term);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    for id in [7, 7 + LOCAL_BITS, Id::MAX] {
                        assert!(!xs.unchanged_by_subst(id));
                    }
                    assert!(xs.unchanged_by_subst(1));
                    assert!(!xs.metas());
                    assert!(!xs.iter().any(|x| x.free(7)));
                });
            }
        });
    }
}
