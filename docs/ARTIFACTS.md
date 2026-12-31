# Compiled elaboration proposals: design and boundary review

## Decision

Add opt-in persistence to the existing serial elaboration session for `check`
and `check --batch`. Do not change package publication, source resolution,
linking, the default filesystem footprint, evaluation or the kernel API.
Artifacts contain proposed **pre-erasure** terms, never an executable or an
admitted environment. Do not load artifacts for bootstrap, traces, or editor
metadata. A miss uses ordinary elaboration. A successful invocation may publish
new proposals only **after** independent replay and [export validation](CHECK-EXPORT.md)
succeed. No export result or admission is stored on disk.

### Source fidelity

Replay alone cannot detect substitution of another well-typed program: both
`n = 1` and `n = 2` check at `Nat`. An artifact must not authorize its own
association with a source. The compiler therefore keeps a separate, private
producer receipt for each key, under the user's state directory. It binds the
key to the exact bytes the local compiler published. The cache directory is
not the authority. Changing a cache payload, even to another legitimate
artifact, is a miss. Verify the bytes that will actually be decoded, not a
path that can subsequently be replaced. The usual local trust assumptions
apply to the installed compiler, process environment, OS and private user
state. A user who controls the compiler or can forge the private receipt is
outside the source-fidelity model; **not even a receipt grants admission**.
This is a local optimization, not an interchange format for trusted modules.

### Invalidation

Use a versioned digest of the running compiler and the ordered linked prefix.
Include the complete symbolic input shape, resolved syntax (including local
lookup candidates, patterns and annotations), module namespaces and direct
dictionary imports including negative search dependencies. Only a uniform
translation of source locations within a header is ignored; move dictionary
binder sites by the same translation. Rebuild data declarations and any
cache-warming segments normally. A new branch or changed body invalidates the
suffix even if the signature is unchanged. The ordered-prefix restriction is
intentional: a transitive reference census does not capture failed searches.
Artifacts can be reused across clients with a common ordered prefix but are
not a dependency scheduler or a source cache.

## Formal review before implementation

Against [TRUST](../crates/verify/TRUST.md#reduced-replay), the
[admission inventory](../crates/kernel/AUDIT.md#admission-and-authority)
and the [ordered batch model](../formal/Naktam/Batch.lean):

* Let `E` be the admitted bootstrap seed, `P` the current linked source, and
  `A` **any** proposed maps of terms. The acceptance condition remains success
  of `recheck(E, submission(P, A))`. In particular the declaration headers,
  constructor order, keys and store shapes are derived from `P`, never from a
  receipt. No new judgment, trusted seed, cache-hit axiom, or replay shortcut
  is introduced. The binder reservation scan and order of checking are intact.
* For source fidelity, induct on the ordered segments of a clean session.
  Equal initial shapes and an equal preceding prefix give the same starting
  context. Require the same fresh-ID boundary and literal-cache history.
  Restore successful signature and definition effects only, in order, using
  current locations and dictionary registration. Re-elaborate everything else.
  Disallow publication on failure. Compare clean and warm outputs in tests;
  mutate a cached proof and check that independent replay still rejects it.
* The Lean model reasons about ordered logical checking. It does **not** prove
  Rust serialization, collision resistance, the OS permission model, dependency
  completeness, elaboration determinism, or the equivalence of editor reports.
  These are engineering obligations, not additional assumptions in the logic.

## Storage and measurement

On Unix, request `naktam check --cache FILE` or combine `--cache` with
`--batch`. The implementation uses `naktam-proposals-v1` below
`$XDG_CACHE_HOME` (default `~/.cache`) for objects and a separate private
`naktam-proposals-v1` below `$XDG_STATE_HOME` (default `~/.local/state`)
for receipts. The roots must be absolute and separate. Use trusted local
user directories. The subdirectories must be owned by the effective user,
with no group or other access. Initialization errors are reported; an
unreadable, mismatched or absent object or receipt is a miss. No symlinks
are followed at either leaf. Files are published by atomic rename. If space
runs out, a failed publication does not change the result of checking.

The v1 key includes the SHA-256 of the running binary; structured hashing
of Rust values is deliberately build-specific, not a portable encoding.
Value groups contain up to 32 headers within an imported namespace or two
headers in the entry namespace. The bounded codec rejects unsupported terms,
truncation and trailing bytes; per-object limits are 32 MiB, depth 256 and
1,048,576 term nodes. Cached files can contain **private source-derived
terms**. There is no automatic eviction. With the compiler stopped, removing
both version directories discards the cache. Removing just the receipts
also invalidates all artifacts. Neither is the Nix store.

From Mathlib, `python3 tests/benchmark.py --naktam PATH --roadmap --cache
--runs 1` uses new processes and empty temporary directories. The first pass
publishes, the second reloads, the third adds a comment that shifts import
spans. In an [initial release sample](benchmarks/mathlib-artifacts.json)
under concurrent load, M52 took 245.04 s to populate and 25.57 s to reload.
2,637 headers came from compiled proposals, 11 were elaborated afresh,
and **all 2,648** were independently kernel checked. This measures the
pre-closure P4 compiler. Times are workload- and machine-dependent.
