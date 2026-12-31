# Formal review: ordered application storage, before P10 implementation

Reviewed `crates/verify/TRUST.md`, `crates/kernel/AUDIT.md`, the frozen
`surface.txt` and `kernel_api` inventory, `core/src/term.rs`, `subst_owned`,
`Reduce::reduce`, `Trial::restore`, `Canonical.lean` and `Batch.lean`.
This is a trusted representation change, **not** a new judgment. No change
to opacity, inference hooks, permitted steps, erasure or admission authority.

## Refinement relation

Read a shared sequence by enumerating its elements in index order. Forget
allocation identities recursively to get the previous vector tree. For a
well-shaped application its logical reading is `foldl Term.app f xs`, not
`Term.app f (last xs)` and not a set. `Canonical.lean` below checks the
following obligations for that reading:

* Extending a partially applied value by a second spine is concatenation in
  left-to-right order. Sharing cannot reorder duplicates or discard a prefix.
* Substitution distributes over the head and **every** element. Under a binder
  the enclosing substitution is lifted as usual; no shared child is rewritten
  in place in another scope.
* Canonical encoding after concatenation has the same decoding as applying
  the two spines. This does not authorize accepting a malformed spine. Keep
  raw empty and nested applications distinguishable for scope checks and keep
  the existing `map_children` reconstruction behavior.

## Rust obligations not proved by the model

Structural equality still includes annotations, IDs, names, modes, lengths
and proofs, for both phases. An alias of immutable storage has the same tree;
a write must first detach the path, including during binder relocation,
argument flattening, substitution, edits to a submission and export. No
shared mutable cells may occur inside the concrete draft/final syntax. A
consuming iterator must yield the complete sequence exactly once even if a
second owner exists. `Arc` uniqueness affects cost only. Traversals must
still visit **occurrences**, not unique allocations: in particular substitution
retains fresh-ID order and capture checks and normalization spends fuel at
the same occurrences. There is no memoized `closed`, equality or validation
bit. Admissions compare pre-erasure values and remain valid if a caller
later mutates a proposal. Every exported operand, even an erased operand,
remains subject to the existing residual checks. Private storage may be
shared across workers but no solver or cache crosses that boundary.

The logical model does not prove Rust ownership, allocation, primitive
execution, capture avoidance of fresh IDs, or the kernel's equivalence to
Lean. Require the Rust regressions, unchanged rejection suite and cross-check
in addition to these lemmas. No trusted boundary is crossed by P9's separate
elaborator-only proposal optimization.
