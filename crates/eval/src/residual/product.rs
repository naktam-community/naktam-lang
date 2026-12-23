//! The evaluator and standalone continuation runtime must agree about
//! demand. Labels are retained for export; types and the redundant index
//! are never evaluated. The spine is strict, individual fields can wait.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Slot {
    Index,
    Field,
    Ordinary,
}

pub fn slot(name: &str, position: usize) -> Slot {
    match (name, position) {
        ("#product.Wrap" | "#product.Join", 0 | 1)
        | ("#product.Cons" | "#product.Prove", 1 | 2) => Slot::Index,
        ("#product.Cons" | "#product.Prove", 3) => Slot::Field,
        _ => Slot::Ordinary,
    }
}

// The host result of independent must be an ordinary constructor spine:
// checked projections and Path readers eliminate it like a source literal.
// Keep the label slots, erase type indices, and never inspect either value.
pub fn pair<V: Clone>(
    first: V,
    second: V,
    tag: impl Fn(&'static str, Vec<V>) -> V,
    hidden: impl Fn(V) -> V,
    text: impl Fn(&'static str) -> V,
    erased: V,
) -> V {
    let index = hidden(erased);
    let mut tail = tag("#product.Nil", vec![]);
    for (key, value) in [("second", second), ("first", first)] {
        tail = tag(
            "#product.Cons",
            vec![hidden(text(key)), index.clone(), index.clone(), value, tail],
        );
    }
    tag("#product.Wrap", vec![index.clone(), index, tail])
}
