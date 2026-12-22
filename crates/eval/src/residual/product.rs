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
