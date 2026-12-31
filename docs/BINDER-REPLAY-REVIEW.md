# Formal review before changing the private cursor rule — 2026-12-31

Read [the design](BINDER-REPLAY.md), [TRUST](../crates/verify/TRUST.md#reduced-replay),
[AUDIT](../crates/kernel/AUDIT.md), [the writer argument](MODULE-REPLAY-REVIEW.md),
`replay`, `let_body`, `declaration`, `data`, elimination, compact arithmetic,
representation and normalization. The entry edit regression failed at 0
instead of 4 restored headers before implementation.

**Checked before implementation.** `nix develop --offline .#formal -c make
formal` passed, including the regression suite and audit of 1,762 theorems
and definitions. In [FreshSupply](../formal/Naktam/FreshSupply.lean),
`compare` proves equality and strict ordering agree for any two bases and
shared fixed IDs within both bounds. `advance` bounds all intermediate
allocations and proves offsets agree. `resume` uses `Observations.rejoin`
for adaptive tests of binding observations and local identity comparisons
at two bases. Results and observations are represented with fixed and private
names distinguished, not as unqualified absolute integers. The audit reported
`propext` and `Quot.sound` only (just `propext` for `advance`); no new axiom,
classical choice or assumption in Naktam. This model does not verify Rust.

## Rust obligations and decision

1. Reserve normally, including unused proposals. Every *matched* submitted
   term is structurally identical and hence fits both bases. The same holds
   for the seed if the maximum over its types and definitions fits both.
   Do not record a run whose seed check fails. Snapshot clears pending
   signatures, caches, locals and entry. Arithmetic templates use a separate
   simultaneous substitution over template placeholders: they never test an
   operand ID against a template variable or emit a placeholder. Other fixed
   operation maps and layouts have no local identities.
2. Induct over the current declaration order. Each matching earlier writer
   denotes identical fixed syntax or the corresponding regenerated effect
   with private IDs numbered relative to the respective base. Check equal
   offsets **even if absolute cursors match**. Only reuse inside the lower
   half of the ID range. During a matched check every `let_body` call to
   `reserve(highest(body))` is therefore within the allowed half and cannot
   advance the cursor: body IDs are already fixed or previously allocated.
   Use checked arithmetic to avoid wraparound. The cursor reconstructed in
   the current run must equal the one a fresh check would have produced.
3. Kernel binding, substitution/capture, rigid comparison, active let
   lookup, shadowing and equality use ID equality or key order, not distance
   or spelling derived from fresh numbers. Allocation order is deterministic;
   comparing names and traversing terms do not charge fuel based on numbers.
   Hence associated runs have the same branches, read keys, cache behavior
   and allocation counts. Apply the adaptive test lemma to those observations.
   Diagnostics from failures are never replayed from cache.
4. Only signature and non-entry value effects are copied, with **no**
   translation of the terms. A generated fold is the exceptional persistent
   use of private IDs. Always run data, including its adapter check, and
   require identical complete proposals, observations, writer versions and
   relative endpoints to retain the version. Thus later readers can compare
   the same relative binding; export always sees current absolute IDs.
   No use of an old fold or alternate fresh numbering in a cold run.

Reject a design that drops cursor comparisons, treats submitted terms as
alpha-equivalent, or copies the old absolute endpoint. Keep P11 barriers for
input shapes, warm caches and entry code. Keep the stricter absolute-base
condition for unqualified headers. Test changed reservations in both
directions, invalid evidence, seed bounds, generated code and counter limits.
