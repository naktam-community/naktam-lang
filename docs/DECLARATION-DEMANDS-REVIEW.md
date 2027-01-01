# Pre-implementation review of declaration demands — 2027-01-01

Reviewed [design](DECLARATION-DEMANDS.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), [trace review](REDUCTION-REUSE-REVIEW.md),
`Kernel::new`, `State::snapshot`, `declaration`, `let_body`, the scope of
session recording, `Checker::item`, `formation`, `judge`, dictionary and
unifier solution writes, both `Normalize` implementations, `reduce`,
`same_nf`, `Fuel::element`, manifest writes and indexed elimination.
Before trusted Rust edits `nix develop --offline .#formal -c make formal`
passed, auditing 1,930 declarations. [DeclarationDemands](../formal/Naktam/DeclarationDemands.lean)
combines adaptive observation stability (including negative lookups) with
resource replay at the new site. Only `propext` and `Quot.sound` occur in
its audited axioms. The result assumes identical queries and preserved
observations. It does **not** verify a Rust cache key or the scoping below.

* A production kernel is not supplied an active table: it snapshots the
  trusted seed without transient fields. Construct a new empty table for
  formation or definition checking and end before map writes, `main` wiring,
  or any subsequent declaration. An error cannot publish a table. The
  header recording scope includes the original reads; a hit requires no
  new reads. The versioned session log cannot carry reduction results.
* The frontend may separately opt in while globals and layouts are fixed:
  after installing the signed name, before installing a body. Do not span
  data, lowering or proof expansion. During this interval neither patterns
  nor arithmetic equations change meaning. `solution` reads an evolving
  map. Centralize writes, including replacements and dictionary choices,
  and clear both modes before each. No unifier data reaches the kernel.
* Rigid locals are compared by exact input syntax. Neither reducer consults
  the typing stack to give rigid locals meanings. A nonempty `let_values`
  map can change them; use only the previous call-local behavior there.
  Empty to nonempty to empty restores the original interpretation. Fresh
  supply movement between calls does not affect a trace that allocates no
  IDs. Guard against literal caches at every use as before, with separate
  tables for law and computation modes. Include only entries eligible by
  the existing trace criteria. Nested normalization is independent: no
  shared mutable borrow, no borrowing a parent's budget or private state.
* `State` is already a public low-level input. A new optional storage field
  must be opaque, empty by default, omitted by snapshot, and never a source
  of authority for `Kernel`, even if manually populated and moved. Explicit
  low-level users must not opt in across mutations. Neither a proposal nor
  a disk or editor checkpoint may seed or retain it. Verify this with raw
  seed, failed-edit, and clean-vs-incremental controls. No new primitive,
  syntax, mode, reduction or positive judgment is justified by this review.

## Fixed-lets refinement, before changing the guard

`DeclarationDemands.reuse` needs equality of every observed answer, not an
empty map. The same theorem applies if all let lookups, including misses,
are fixed until the next unconditional invalidation. Reviewed the raw
`let_values` inventory: kernel `let_body` pushes and pops, checker blocks,
input splitting, pattern refinement, branch restoration, pending goal
restoration and header cleanup. Route each through an invalidating writer,
including replacements of equal-size maps. Freeze the read/write inventory
in tests. No assumption about an ID being larger than keys in the table,
absence of captures, lexical stack length or locality of a let's use. Keep
separate mode tables, empty manifest guards and solution invalidation.
Use additional tests on overwrites, restoration, fresh contexts and removal.
