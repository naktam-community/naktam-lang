# Review before changing reduction — 2027-01-01

Reviewed [the design](REDUCTION-REUSE.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), `Fuel`, `reduce`, `finish_step`, `same_nf`,
`logical_step`, `reduce_recursor`, `unfold_global`, `subst_owned`, `Checker`'s
solution, equation and pattern hooks, `Environment`, and the replay recorder.
`nix develop --offline .#formal -c make formal` passed **before** the Rust
change (1,928 declarations, `propext` and `Quot.sound` only). The
[trace model](../formal/Naktam/Demand.lean) proves `replay`, `nested` and
`resume` for depth offsets and positive fuel with strict slack. It does not
establish that a Rust trace is deterministic, that the admission conditions
are complete or that an arbitrary external implementation of `Normalize`
is pure. Only the two production implementations are used by verification;
no external implementation can be installed into kernel replay.

* Candidate input must equal the original term structurally. Both source
  and result must be cheap immutable clones; no in-place edits through
  shared storage. Equality includes local numbers **and** their labels,
  hidden arguments, pattern arms and annotations. Slot collisions miss.
* A table lives only in one fuel object, subordinate to one `nf`, `simplify`
  or comparison, never in a `State`. This freezes environment, solution map,
  let bindings, equation availability, layouts and computation mode. Nested
  `nf` on an indexed constructor has a fresh independent budget. Fresh IDs
  are monotone, as are literal cache insertions during reduction. Require an
  unchanged cursor over the recorded call. Restrict to empty literal caches
  at recording and reuse, including the computation cache on a law run.
  An unused cursor cannot influence a computation that allocates no IDs.
  A cache write in a nested call prevents reuse in the enclosing call.
* `reduce` and `same_nf` check depth. Include both, plus the `finish_step`
  literal-list shortcut. Sequential beta steps and a neutral recursor use
  the same budget. Depth only increases in subcalls, and a zero budget
  stays zero except for `element`; exclude the latter from a saved trace.
  Bound reuse with strict slack on **both** depth and fuel. Propagate child
  peaks through hits and misses. Test-only batch-list reductions cannot
  supply a trace. A result at a cutoff is not a completed trace.
* A prior read, including any miss, is already observed inside the same
  recording scope. No key can omit a new read: equality plus fixed state
  and identical branching imply identical underlying reads. No reuse
  outside one demand, especially not across two headers or two checkers.
  Compare to a test-only disabled run on valid and corrupted submissions,
  budgets, nested limits, capture and caches. Reject any proposal to use
  this information to recognize proofs, skip arguments or refill fuel.
