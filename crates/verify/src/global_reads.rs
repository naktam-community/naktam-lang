//! Test-only view of the elaborator's global bindings. Do not implement Deref:
//! a new way of reading the map needs an explicit dependency decision here.
use super::*;
use std::{collections::btree_map, ops::Index};

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(super) struct Reads {
    names: BTreeSet<String>,
    all: bool,
}

impl Reads {
    pub fn intersects(&self, changed: &BTreeSet<String>) -> bool {
        !changed.is_empty() && (self.all || !self.names.is_disjoint(changed))
    }
}

#[derive(Default)]
pub(super) struct Globals {
    bindings: BTreeMap<String, Binding>,
    current: RefCell<Option<Reads>>,
    pub reads: Vec<Reads>,
}

impl Clone for Globals {
    fn clone(&self) -> Self {
        // A copy escapes this map's observer. Treat it just like iteration;
        // the new checker starts with bindings, not another pass's trace.
        self.record_all();
        Self {
            bindings: self.bindings.clone(),
            ..Self::default()
        }
    }
}

impl Globals {
    pub fn begin(&mut self) {
        assert!(self.current.get_mut().replace(Reads::default()).is_none());
    }
    pub fn end(&mut self) {
        self.reads.push(self.current.get_mut().take().unwrap());
    }
    fn record(&self, name: &str) {
        if let Some(r) = self.current.borrow_mut().as_mut()
            && !r.all
            && !r.names.contains(name)
        {
            r.names.insert(name.to_owned());
        }
    }
    pub fn get(&self, name: &str) -> Option<&Binding> {
        self.record(name);
        self.bindings.get(name)
    }
    pub fn get_mut(&mut self, name: &str) -> Option<&mut Binding> {
        self.record(name);
        self.bindings.get_mut(name)
    }
    fn record_all(&self) {
        if let Some(r) = self.current.borrow_mut().as_mut() {
            r.all = true;
        }
    }
    pub fn iter(&self) -> btree_map::Iter<'_, String, Binding> {
        self.record_all();
        self.bindings.iter()
    }
    // The only copy that cannot escape: give the probe the complete map,
    // then merge the actual lookups even if lowering rejected the proposal.
    pub fn candidate(&self, state: &State, body: &Term, ty: &Term) -> bool {
        let kernel = Checker::kernel_from(state, self.bindings.iter());
        let mut current = self.current.borrow_mut();
        let Some(reads) = current.as_mut() else {
            return kernel.candidate(body, ty);
        };
        let (accepted, names) = naktam_kernel::testing::candidate_reads(kernel, body, ty);
        reads.names.extend(names);
        accepted
    }
    // Writes don't expose the overwritten binding. Membership queries do
    // observe absences: a renamed constructor can occupy a previously free key.
    pub fn insert(&mut self, name: String, binding: Binding) {
        self.bindings.insert(name, binding);
    }
    pub fn remove(&mut self, name: &str) {
        self.bindings.remove(name);
    }
    pub fn keys(&self) -> btree_map::Keys<'_, String, Binding> {
        self.record_all();
        self.bindings.keys()
    }
    pub fn contains_key(&self, name: &str) -> bool {
        self.record(name);
        self.bindings.contains_key(name)
    }
    pub fn len(&self) -> usize {
        self.record_all();
        self.bindings.len()
    }
}

impl Index<&str> for Globals {
    type Output = Binding;
    fn index(&self, name: &str) -> &Binding {
        self.record(name);
        &self.bindings[name]
    }
}

impl<'a> IntoIterator for &'a Globals {
    type Item = (&'a String, &'a Binding);
    type IntoIter = btree_map::Iter<'a, String, Binding>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[test]
fn a_copy_cannot_escape_the_active_header_unobserved() {
    let mut globals = Globals::default();
    globals.begin();
    let mut copy = globals.clone();
    globals.end();
    let changed = BTreeSet::from(["absent".into()]);
    assert!(globals.reads[0].intersects(&changed));
    copy.begin();
    copy.end();
    assert_eq!(copy.reads, [Reads::default()]);
}

#[test]
fn lowering_records_success_failure_and_misses_without_escaping_the_header() {
    let mut s = PRELUDE.with(Checker::prelude_context);
    for (name, ty, ok) in [
        ("True", "Bool", true),
        ("False", "Nat", false),
        ("missing", "Nat", false),
    ] {
        s.globals.begin();
        s.globals.get("Nat").unwrap();
        assert_eq!(s.lowering_candidate(&c(name), &c(ty)), ok);
        s.globals.end();
        assert_eq!(
            s.globals.reads.last().unwrap(),
            &Reads {
                names: BTreeSet::from(["Nat".into(), name.into()]),
                all: false,
            }
        );
    }
}
