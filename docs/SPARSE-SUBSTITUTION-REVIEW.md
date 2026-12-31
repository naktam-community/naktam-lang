# Formal review before changing substitution — 2026-12-31

Reviewed [the design](SPARSE-SUBSTITUTION.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), `map_children`, `free`, `captures`, both
substitution traversals, `zonk`, and reduction's depth/fuel boundaries.
`nix develop --offline .#formal -c make formal` passed before changing the
implementation, including regression tests and the 1,799-declaration audit.
[Canonical.sub_fixed and spine_fixed](../formal/Naktam/Canonical.lean)
show structural identity of substitution on the logical fragment when all
variable occurrences are fixed, and that the original argument list can be
used in that case, even if the head changes. The audit reports only `propext`
and `Quot.sound`. There is no new kernel assumption.

The model does not verify Rust IDs, representation or capture tests. The
proposed Rust check is stronger than absence of a free occurrence: no matching
local at all, including shadowed positions. Thus `free` is false throughout,
`captures` cannot rename, domain and range stay identical, and no fresh ID
is allocated. No substitution rule consults meta solutions or global maps.
The only other structural changes possible are collapsing empty applications
or flattening applications in head position. Reject both shapes at **any**
depth in skipped syntax. Recurse into annotations, lists, both product
children and residual case bodies, never into pattern labels. A changing
head can expose an application and must still be flattened by the ordinary
path. A failed or incomplete scan must be indistinguishable from not trying.

The probe must be independent of the conversion fuel counter and not skip
normalization, case selection, proof checking or branch observations. Use
the old unconditional mapping as a separate reference in differential tests;
comparing two optimized paths alone could hide the same bug in both.
