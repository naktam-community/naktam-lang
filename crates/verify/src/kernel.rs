//! White-box regression fixtures. Production replay is in naktam-kernel.
use super::*;
use naktam_core::term::Fields;
use naktam_kernel::testing::{Probe, highest};
mod census;
pub(crate) use census::load_entry;
mod closures;
mod crosscheck;
mod incremental;
pub(crate) use incremental::assert_executable;
mod tests;
