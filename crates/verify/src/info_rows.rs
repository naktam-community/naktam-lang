use super::Info;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

/// Published editor rows are shared with the last successful checkpoint.
/// A caller can still edit its own report without changing that checkpoint.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct InfoRows(Arc<Vec<Info>>);

impl std::fmt::Debug for InfoRows {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl From<Vec<Info>> for InfoRows {
    fn from(rows: Vec<Info>) -> Self {
        Self(Arc::new(rows))
    }
}

impl Deref for InfoRows {
    type Target = Vec<Info>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for InfoRows {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0)
    }
}

impl<'a> IntoIterator for &'a InfoRows {
    type Item = &'a Info;
    type IntoIter = std::slice::Iter<'a, Info>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut InfoRows {
    type Item = &'a mut Info;
    type IntoIter = std::slice::IterMut<'a, Info>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl IntoIterator for InfoRows {
    type Item = Info;
    type IntoIter = std::vec::IntoIter<Info>;

    fn into_iter(self) -> Self::IntoIter {
        Arc::unwrap_or_clone(self.0).into_iter()
    }
}
