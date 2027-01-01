use super::Span;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

/// Location-independent presentation data. Matching text alone does not
/// imply matching completions or hole suggestions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfoDisplay {
    pub ty: String,
    pub suggestions: Vec<String>,
    pub fields: Vec<String>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Info {
    pub span: Span,
    pub definition: Option<Span>,
    pub resolution: bool,
    pub display: Arc<InfoDisplay>,
}

impl Deref for Info {
    type Target = InfoDisplay;

    fn deref(&self) -> &Self::Target {
        &self.display
    }
}

impl DerefMut for Info {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.display)
    }
}

impl std::fmt::Debug for Info {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Info")
            .field("span", &self.span)
            .field("ty", &self.ty)
            .field("definition", &self.definition)
            .field("suggestions", &self.suggestions)
            .field("resolution", &self.resolution)
            .field("fields", &self.fields)
            .finish()
    }
}

// Only new rows need a lookup. Restored rows already own shared displays.
#[derive(Default)]
pub(super) struct Displays(std::collections::HashSet<Arc<InfoDisplay>>);

impl Displays {
    pub fn share(&mut self, value: InfoDisplay) -> Arc<InfoDisplay> {
        if let Some(prior) = self.0.get(&value) {
            return prior.clone();
        }
        let display = Arc::new(value);
        self.0.insert(display.clone());
        display
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_hover_text_does_not_merge_distinct_completions_or_suggestions() {
        let mut displays = Displays::default();
        let value = InfoDisplay {
            ty: "Record".into(),
            fields: vec!["left".into(), "right".into()],
            suggestions: vec!["x".into()],
        };
        let first = displays.share(value.clone());
        let mut different = value.clone();
        different.fields.reverse();
        assert_eq!(displays.share(different.clone()).as_ref(), &different);
        let mut local = value.clone();
        local.suggestions = vec!["y".into()];
        assert_eq!(displays.share(local.clone()).as_ref(), &local);
        assert!(Arc::ptr_eq(&first, &displays.share(value)));
    }
}
