//! White-box regression fixtures. Production replay is in naktam-kernel.
use super::*;
use naktam_core::term::Fields;
use naktam_kernel::testing::{Probe, highest};
mod census;
mod closures;
mod crosscheck;
mod incremental;
mod tests;
