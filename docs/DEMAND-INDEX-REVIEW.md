# Pre-implementation review of candidate selection — 2027-01-01

Reviewed [design](DEMAND-INDEX.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), [trace](REDUCTION-REUSE-REVIEW.md) and
[scope](DECLARATION-DEMANDS-REVIEW.md) reviews, `reduce`, `compute`, `Fuel`,
`slot`, `Term::split`, `Spine`, `same_nf` and the session observer. The
pre-implementation `nix develop --offline .#formal -c make formal` passed
with 1,972 audited declarations. [DemandIndex](../formal/Naktam/DemandIndex.lean)
shows the split: `selected` transfers the existing trace lemma to an exact
candidate, and `independent` proves independence from any selector for
which a returned exact hit is valid. `selected` uses `propext` and
`Quot.sound`; `independent` has no axioms. The hypotheses are not a proof
of the Rust implementation or a validation of arbitrary cached judgments.

* An index does not authorize a hit, even for the same pointer. Keep
  `saved.input == *t` after both resource checks, including all arguments,
  annotations, local numbers and labels. No hash or physical identity as a
  replacement. A collision, missed opportunity or eviction can only change
  cost by falling back to the same `compute` or trying another candidate.
* Sample only a fixed amount of immutable syntax, even on malformed input.
  No assumptions about saturation, nonempty spines or grammar. No unchecked
  arithmetic, allocation, new data on the trusted surface, name lookup,
  solution access, cursor effect, recursion through arbitrary depth or host
  operations. Keep all table lifetimes, modes and trace exclusions intact.
* Different winners exercise different combinations of nested hits. Recheck
  the original cutoff, peak, manifest, capture and lookup differentials;
  compare misses and nonidentical labels even on deliberate collisions.
  Compare a fresh run with all reuse disabled, mutated submissions, edited
  graphs and the full corpus. No change to the admission or export decision.

Before the two-path experiment: sampling the first argument as well as the
last, each for up to eight links, preserves all of the above. Use only the
existing `split` (one match), `first`/`last`, constant string length and
final byte, and local IDs modulo a small power of two. Mix with bounded
unsigned arithmetic. Avoid a duplicate walk on unary input.

Before testing direct mapping: remove only the second candidate and its
shift. Preserve lazy allocation, the 128-entry bound and all semantics of
hits. Inspect the surface change to the private `Table` alias. Colliding
inputs can displace a valid trace sooner but can never select one for an
unequal input. Slot values remain bounded by `% SLOTS` and every caller
uses the same table length. The `independent` lemma does not assume any
minimum associativity or retention policy.

The direct-mapped layout increased allocation volume. For the converse
experiment use four-way buckets, 32 buckets in all, still 128 entries.
Insertion shifts existing candidates by one position and discards the
oldest; no mutation of live terms or of charges. Additional candidate
probes must use exactly the existing hit checks. Given the strict guard
on each trace, slot count and candidate order remain performance choices.
