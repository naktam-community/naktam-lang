//! The linker concatenates file spans. Accept a moved item only when a single
//! offset translates *every* source location and the full linked items agree.
use super::*;
pub(crate) use naktam_elab::relocate::{checked, shift, translate};

pub(crate) fn offset(old: &Item, new: &Item) -> Option<isize> {
    if old == new {
        return Some(0);
    }
    let delta = new
        .name_span
        .start
        .checked_signed_diff(old.name_span.start)?;
    if delta == 0 {
        return None;
    }
    let mut item = old.clone();
    translate(&mut item, delta)?;
    (&item == new).then_some(delta)
}
