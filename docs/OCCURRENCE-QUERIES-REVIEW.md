# Review before reusing occurrence summaries — 2027-01-01

Reviewed [design](OCCURRENCE-QUERIES.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), [storage review](SPINE-SUPPORT-REVIEW.md),
`Term::{children,any,free,metas}`, `Spine::{support,deref_mut}`, `scan`,
`captures`, both substitutions, `zonk`, unused-argument reduction,
`Kernel::let_body`, frontend dictionary and lowering uses. The previous
scan has no callbacks except its own traversal. This is a trusted syntax
query change even without changing any public method signatures.

Before Rust changes `nix develop --offline .#formal -c make formal` passed
with 2,047 audited definitions and theorems. [OccurrenceQueries](../formal/Naktam/OccurrenceQueries.lean)
models named local occurrences, binding, holes and branching. `necessary`
and `filter` justify a negative prefilter, not a positive free-variable
answer. `metaFlag` separates the hole tag from every local. The three
results use `propext` only. The projection of Rust syntax into that model,
bit operations, copy-on-write, concurrency and query call sites are not
verified by Lean.

* A syntactic local sets its tag even if shadowed. A free occurrence must
  therefore set the tag. A zero word (unknown) or set local bit requires
  the ordinary binder-sensitive query. Check heads separately. A `Pi` binds
  only in its range, never its domain. Neither ID zero nor coincident names
  can justify dropping a visit. Preserve the exact Boolean for open terms,
  malformed spines, nested scopes, and partial probes. The optimization
  cannot itself justify ignoring a lambda argument, eliding a capture rename
  or admitting a term. Those decisions keep their original tests.
* For a meta flag reserve one distinct position, separate from the ready
  bit and local tags on every word size. Record `Meta` and not `Certificate`,
  even when the numerical payloads coincide. A complete flag equals the
  disjunction of this syntactic test over all arguments. Solving a meta
  changes no syntax. Do not resolve, normalize or inspect any environment.
  Unknown answers must descend; do not change `any` for arbitrary callbacks.
* Use only complete summaries from the existing private scanner. A cold
  bounded fill, if used, can fail and must not publish a partial word or
  restart probing indefinitely. Preserve depth/work bounds, fallback,
  atomic publication, invalidation before mutable access, structural
  equality and absence of externally supplied flags. Test both untouched
  and warmed graphs against recursive references that use neither shortcut;
  rerun mutation controls, fresh IDs, edits, compiler and Mathlib checks.

## Encoding refinement before the second experiment

Reserving two bits instead of one changes collisions in the substitution
probe. The first release experiment increased allocations on M31/M42 while
decreasing them on M52. Test preserving the original tag modulus. There is
no need for a distinct ready bit: the *saturated* union, where every local
bucket and the hole flag are set, rules out nothing. Use this as the
unknown sentinel. A freshly computed saturated summary is still complete
and can participate in a parent union; a later read must fall back, even if
the meta bit appears set. Never treat an unknown meta bit as a fact. A
known zero is a fully scanned vector without locals or metas. Reset to the
sentinel before mutation. Equivalently store the complement, with zero
unknown as before and a one bit indicating proved absence. No assumption
about rarity of saturation. Test a saturated vector and subsequent removal.
For the bounded-fill variant, avoid amplifying failed speculation down a
long chain; compare to warmed-only reads on actual workloads.
