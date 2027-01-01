# Review before retaining inert heads — 2027-01-01

Reviewed [design](INERT-HEADS.md), [trust interface](../crates/verify/TRUST.md),
[kernel inventory](../crates/kernel/AUDIT.md), `Reduce::{reduce,compute}`,
`lookup_body`, `transparent_body`, `unfold_global`, `logical_step`,
`representation`, `State` let writes, the read recorder and both production
implementations of `Normalize`. Before Rust changes, offline `make formal`
passed with 2,056 audited declarations. [InertHeads](../formal/Naktam/InertHeads.lean)
models the duplicate miss with an arbitrary continuation and intervening
reads (`miss`, `propext` and `Quot.sound`), and accounting at a zero-cost
leaf including cutoffs (`visit`, `propext`). An initial automated proof
needed choice and failed audit; the explicit constructive proof passed.
Neither lemma proves the Rust eligibility predicate or reducer soundness.

* Only a genuine observed body miss on a non-`NatZero` constant, or a
  let miss on a local ID. An opaque compact definition is not a miss.
  Preserve `lookup_body` and therefore its recording **before** argument
  traversal. These maps are immutable for the duration of `compute`,
  including all recursive calls. Negative reads are sets, not counts.
  No observation crosses a header or replaces a replay judgment.
* A leaf isn't an application so it cannot hit or populate a demand slot.
  At a cutoff `zonk` copies this leaf exactly. Otherwise an unbound local
  has no let step and a missing ordinary global has neither definition nor
  cache lookup after the miss. Neither can consume a step, create a fresh
  binder, alter a manifest, or visit any child. Record the full depth at
  the original site after the arguments. Do not change application cost.
* Preserve demand prediction, argument evaluation, recursor selection,
  law dispatch, transport and representation steps. A missing global may
  still denote a primitive. Even after a miss dispatch may replace the
  head; never reuse the original in that case. Return the leaf itself
  on an empty residual spine. Test malformed, cutoff, compact, bound and
  unbound cases with the full head traversal restored in test builds.
