# Formal review before changing application heads — 2027-01-01

Reviewed the [design](SHARED-HEADS.md), [trust interface](../crates/verify/TRUST.md),
[kernel inventory](../crates/kernel/AUDIT.md), frozen `surface.txt`,
[spine review](SHARED-SPINES-REVIEW.md), `Term::{export,app,map_children}`,
`subst_owned`, `Normalize::subst`, `Reduce::compute`, the proposal codec
and `Canonical.lean`. No change to the permitted conversion rules or
the authority of a submission. This changes a public recursive edge in
the trusted representation, so update the frozen enum explicitly.

## Refinement

Read every head handle as its complete term, recursively, preserving both
phases. Two references to the same head may live under different binders,
with different arguments and environments. Treat clone as duplication of
this reading. A write on one path must detach that path first; taking a
head by value must yield the same term with or without other owners.
`App` still has two independent fields. `Canonical.spine_sub` distributes
substitution over the head **and** its own argument sequence. Nested or
empty malformed spines have no new construction or repair rule.

Before Rust changes, `nix develop --offline .#formal -c make formal`
passed (2,051 declarations). [SharedHeads](../formal/Naktam/SharedHeads.lean)
models detaching a head at a fresh reference distinct from the retained
one. `isolated` establishes the preserved old occurrence and the substituted
new one (`propext`). `occurrences` checks canonical decoding of two uses
under independent substitutions (`propext`, `Quot.sound`, inherited via
the existing Lean development). These are Lean proof dependencies, not
new object-language assumptions. The model does not prove Rust ownership,
allocator behavior, fresh-ID management, resource use, or kernel soundness.

## Rust review obligations

* Only `Arc`'s safe immutable access, detaching mutation and owned extraction
  for the concrete phases. No shared mutable term payload. Physical sharing
  must not change equality, which still compares full syntax including
  annotations, binder names and IDs, modes, and evidence before erasure.
* A mutated head cannot stale the argument-only occurrence word. An edit
  under an argument must still cross `Spine::deref_mut`. Preserve the
  read order, shadowing, freshness and capture checks for substitution.
  A constant or nonmatching local leaf can be retained during substitution:
  neither has a child, a target occurrence, an environment read nor a
  fresh-ID effect. Never apply this reasoning to reduction or conversion.
* Preserve the argument-before-head order and shared budget of reduction,
  including stuck and malformed heads. Do not cache evaluation across
  occurrences. Export must visit even erased arguments and keep its iterative
  block walk. Each admission sees an immutable pre-erasure tree; detached
  edits must still be compared to the old proposal. No pointer serialized,
  no disk or editor data admitted as a judgment. Require fresh-vs-incremental
  tests, mutation cases, resource checks and full compiler verification.

## Implementation correspondence

`SharedHeads.fixedHead` makes the fixed-head case explicit using
`Canonical.spine_sub` and `sub_fixed`. The Rust predicate is sufficient,
not exhaustive: in the logical fragment a different local is fixed by
substitution, and constant syntax has no local occurrence. The Rust case
for named globals (outside the model) simply reads the `Const` constructor;
substitution has no unfolding rule. The ordinary fallback for changing
heads still handles replacement by a partial application. Both fixed-head
shortcuts are disabled by the test-only copying substitution control.

The only public snapshot change is `Box<Self>` to `Arc<Self>` on `App`.
The CLI, evaluator and proposal decoder still construct a separate head
for each new application. Only safe `Arc` operations are used. In
particular, drop order or the uniqueness of a head may affect cost, not
which local is bound. The mutable module and record walks detach before
renaming. The pre-erasure replay comparison is unchanged.

The final offline audit included 2,052 theorems and definitions;
`SharedHeads.fixedHead` depends only on `propext`. The Rust mutation,
copying-substitution differential, construction and replay checks are
reported with the [measurements](SHARED-HEADS.md).
