//! The elaborator can inspect a definition, but it must identify the key.
//! Never hand a raw map to search or lowering: a failed lookup matters too.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Bodies<'a>(&'a State);

impl<'a> Bodies<'a> {
    pub fn new(state: &'a State) -> Self {
        Self(state)
    }

    pub fn get(self, name: &str) -> Option<&'a Term> {
        #[cfg(test)]
        return naktam_kernel::testing::lookup_body(self.0, name);
        #[cfg(not(test))]
        self.0.defs.get(name)
    }

    pub fn require(self, name: &str) -> &'a Term {
        self.get(name).expect("missing definition")
    }

    // Membership observes only the domain. Adding/deleting a declaration
    // already invalidates its suffix, independently of any recorded reads.
    pub fn contains(self, name: &str) -> bool {
        self.0.defs.contains_key(name)
    }
}

impl Checker {
    // Do not expose the old value returned by BTreeMap::insert.
    pub(super) fn define(&mut self, name: String, term: Term) {
        self.defs.insert(name, term);
    }
}
