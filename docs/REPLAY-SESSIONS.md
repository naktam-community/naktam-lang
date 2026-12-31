# Ordered replay sessions — design and formal review

This is the P7 design. See [module replay](MODULE-REPLAY.md) and its
[formal review](MODULE-REPLAY-REVIEW.md) for P11, which replaces the
single-prefix policy while retaining ordered preflight and export.

## Decision and scope

Add a kernel-owned, in-process session for programs with common imports. The
normal replay implementation still visits the complete linked submission
in order. Only the kernel can produce, inspect and reinstall admission
records. Never serialize them. No metadata, digest, receipt, typing claim or
reuse count supplied by the elaborator suffices to reinstate a judgment.
A session owns one fixed, independently admitted bootstrap seed. It must not
be possible to splice histories from different seeds, reuse solver state,
assume an opaque signature, or retain a partial success after failure.

## Review before changing the Rust boundary (2026-12-30)

Read [the frozen trust interface](../crates/verify/TRUST.md#reduced-replay),
[the rule inventory](../crates/kernel/AUDIT.md), `replay`, `declaration`,
`data`, `entry`, and `recheck`. The new authority is a **private** chain of
already checked declaration effects, not a public constructor for admitted
declarations. This is part of the Rust trusted base even though the logical
rules and primitive set are unchanged. The external surface should expose
only a session bound to one kernel, a complete recheck operation and a count.

**Formal result.** Before implementing the Rust path, added and checked
[`Batch.replay_append`, `Batch.resume`, `Batch.resumed_client`](../formal/Naktam/Batch.lean).
`nix develop --offline .#formal -c make formal` built the model, checked the
axiom inventory (1,651 theorems and definitions), and passed the regression
file with warnings as errors. The new results use only dependencies allowed
by the existing audit. For any common prefix `p`, a successful replay of
`p ++ old` entails that replaying `p ++ new` has exactly the result of
checking `new` at **both** `context Γ p` and `values σ p`. The prefix is a
list of complete logical declarations, not a list of names or signatures.
The proof does not require `new` to succeed. The client theorem uses the
existing full-batch theorem, not an axiom about cached judgments.

**Rust obligations beyond that theorem.** The Lean model does not verify the
Rust implementation, representation operations, resource limits, data
layouts, input bindings, name resolution, serialization or executable export.
The refinement argument is induction over matching headers:

1. Run the unchanged whole-submission declaration validation and highest-ID
   scan first. Require identical ordered input keys, store kinds and selected
   outputs. Start from the fixed seed. Require exactly the same reserved
   fresh counter, not merely enough available IDs. No assumption about alpha
   invariance of resource-sensitive reduction or generated fold code is needed.
2. Reuse a signature only for the same header kind, name and literal proposed
   type. Reinstall the old independently formed signature **without** putting
   its name in scope. For ordinary definitions require identical name, type
   and complete body (including proof and annotation subtrees), before erasure.
   Reinstall only the kernel's admitted values and order; advance the cursor
   to its previously observed value. No conversion-based match, prefix hash,
   out-of-order lookup, or skipping over a mismatch is valid.
3. Regenerate all data declarations through `Kernel::data`. To continue past
   one, require the same family, parameter count, constructor order, proposed
   types and generated eliminator types/layouts including absences. The same
   seed, prefix and cursor reproduce generated code. A different prefix or
   any changed branch invalidates its suffix. No restored definition can
   choose a representation shortcut or a handler layout.
4. Do not retain a prefix across a warmed literal cache, a residual local or
   let, the entry point, or the end of imports. These conservative boundaries
   avoid importing reduction state or host wiring. `main` and every entry
   module declaration are checked normally. A first mismatch ends reuse for
   this run. Reconstruct the entire new executable from the kernel environment
   and publish a new checkpoint only after successful export. A failed run
   leaves its predecessor untouched.
5. Compare warm/cold results and exact diagnostics on input changes, malformed
   spines, broken evidence, forward references, fresh bound changes, data
   edits, truncation and repair. Keep bootstrap sealing, lowering candidates,
   ordinary fresh invocations and the Rust/Lean crosscheck on fresh kernels.

The existing kernel API and raw-map inventory tests must record these new
sites explicitly. The audit is not permission to put arbitrary parsed
artifacts into kernel state. An elaboration checkpoint, even a complete disk
hit, still supplies only a proposal.
