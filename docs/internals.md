# Compiler and trust boundaries

## Derivation descriptions and references

`Std.Build.Drv` is a checked recipe record, not a primitive. The compiler
links the [identity kind](../crates/verify/src/identity.nk) before assuming
one private family over it. `Std.Object.Store` and `Std.Object.Producer` name
the artifact and producer cases. Replay constructs each input
type from the private index, not the spelling in the program. See the
[design and formal comparison](DERIVATIONS.md).

## What belongs in the core?

**A name being available without an import does not make it a primitive.** If a definition can be written and checked in Naktam, put it in `Std` by default. The [initial data declarations](../crates/verify/src/data.nk) and [implicit prelude](../crates/verify/src/prelude.nk) supply definitions every module needs. For example:

```haskell
Nat ::= { NatZero : Nat; NatSucc : Nat -> Nat; }
List ::= a => { ListNil : List a; ListCons : a -> List a -> List a; }
Bool ::= { True : Bool; False : Bool; }
Maybe ::= a => { Nothing : Maybe a; Just : a -> Maybe a; }

foldNat : @{a : Type} -> a -> (Nat -> a -> a) -> Nat -> a
foldNat = base => step => recNat (n => a) base step

foldList : @{a : Type} -> @{b : Type} -> (a -> b -> b) -> b -> List a -> b
foldList = step => base => iterList base step

Packages : List Text -> Type
Packages = KnownMap Drv

Requires : List Text -> List Text -> Prop
Requires = needed => available => All (key => Member key available) needed

divide : Nat -> (n : Nat) -> ?{n > 0} -> Nat
divide = x => n => quotient x n (nonzero n evidence) (n - 1)
```

These declarations go through the same elaboration and core recheck as user code. `Bool` and `Maybe` get ordinary generated eliminators: `foldBool yes no b` and `foldMaybe fallback f value` take handlers in constructor order. `Packages` is a type alias. Its [map interface](../crates/verify/src/maps.nk) exposes one read operation and a checked replacement contract. [Naktam adapters](../crates/verify/src/map-reads.nk) require membership evidence for static projection and return `Maybe` for dynamic lookup. `/` calls `divide`. Its two private imports are a [proof that a positive natural cannot be zero](../crates/verify/src/order.nk) and a [checked recursive worker](../crates/verify/src/arithmetic.nk) that requires that proof. The worker counts complete groups of `n`, starting its countdown at `n - 1`.

The [definitions of `+`, `-` and `*`](../crates/verify/src/naturals.nk) recurse on `Nat`. Before enabling fast integer operations, the checker replays their [constructor equations](../crates/verify/src/natural-steps.nk). Those equations drive computation on open terms: `x + 0` reduces to `x`. The reverse order, `0 + x`, needs a [checked theorem](../crates/verify/src/natural-laws.nk) when `x` is unknown. Large literal operands still use compact integers, not chains of successors.

The [list comparison library](../crates/verify/src/comparators.nk) checks `sameLength` before comparing elements. The worker `pairs` stops at the first mismatch or undecided comparison. Before enabling either shortcut, the checker replays [four worker equations and the length specialization](../crates/verify/src/pairs-steps.nk). Only `sameLength` gets a direct length check; Rust never inspects a comparator's source or compiled body to decide whether to skip it.

The [kernel trust inventory](../crates/verify/TRUST.md) describes the current elimination-based core. The installed prelude contains no self-recursive definitions. Signed, flat matches can elaborate to ordinary recursor applications; [indexed and nested coverage](../crates/verify/src/indices.rs) remains available for cases that need it. These are internal changes, not new syntax.

The [Rust reduction roadmap](ROADMAP.md) separates the **logical core** from the **host interface**. The [kernel audit](../crates/kernel/AUDIT.md) and [frozen interface](../crates/verify/TRUST.md#frozen-interface-kernel-xxxii) identify the remaining trusted Rust decisions and the checks against expanding them:

| Layer | Responsibility |
| --- | --- |
| Logical core | Sorts, dependent functions, application, inductive declarations and elimination, equality and conversion. Source recursion lowers to checked eliminators, local bindings to lambda applications, and ordinary records and dependent pairs to library data. |
| Other compiler-supported operations | Compact literal storage, arithmetic, text, known maps and evidence search. Comparison still produces `True` or `False`, and dynamic lookup produces `Just` or `Nothing`. |
| Host interface | Supply a typed record or `KnownMap Drv keys`, preserve artifact and output references in text, construct derivation nodes and lower machine programs to native images. Recipe and scheduling policy belong in Naktam. |

The [trust inventory](../crates/verify/TRUST.md#assumed-signatures) lists every assumed signature and explains why it remains. A [bootstrap test](../crates/verify/src/audit.rs) checks the list and argument modes against the installed prelude. These signatures are **not** a complete list of compiler rules. For instance, equality and substitution have [typing rules in Rust](../crates/kernel/src/lib.rs). The [private build interface](../crates/verify/src/host.nk) accepts typed arguments from checked recipe adapters.

Records are [checked GADT products](../crates/verify/src/product.nk), including during bootstrap. Record syntax elaborates to ordinary constructor and function applications, with no primitive record type, literal or projection in core syntax. `KnownMap` retains an opaque binding table; it is not a second record representation.

The evaluator, text specializer and native continuations use the [same constructor layout](../crates/eval/src/residual/product.rs) to return an ordinary `{ first, second }` product from `independent`. Both requests remain dependencies, but projecting one field need not force the other pure payload.

The linker selects only declared artifact imports, sharing one symbolic slot
per quoted lock key. It wraps the body and any signature of `main` with a
private `#inputs` binder. Only that binder receives an entry argument;
source-level functions never do. Without imports the entry has no argument,
even when the lock is nonempty.

Derivation-only slots use `Packages`. Mixed input records use the [same
constructor builder](../crates/core/src/product.rs) as source literals. Their
symbolic slots are numbered before sorting the record fields. Replay checks
the exact wiring and types. Execution fills the slots from the verified
manifest without querying a store. Graph construction checks the replayed
result type for `Build` before evaluation, since a completed computation may
already have reduced to its payload.

`KnownMap` replacement accepts a product directly. The [shared layout](../crates/verify/src/layout.nk) derives the keys and the required type of every field from one layout. The layout and the proof that the keys already exist are erased. Both runtimes read the actual cell labels and copy bindings without forcing their values.

## Low-level machine code

[Std.Machine](../Std/Machine.nk) separates word expressions, statements and functions. The [`linuxX86_64` signature](../crates/verify/src/product-host.nk) accepts routine and token products directly. The [decoder](../crates/eval/src/native.rs) reads each product once, checks that text carries no store dependencies and bounds machine words to 64 bits. The result is an opaque `NativeImage`. The [native backend](../crates/native/src/lib.rs) validates the operation stream, call arities, operand stack, structured branches and argv reservations. It [lowers the validated program](../crates/native/src/lower.rs) to Cranelift SSA. Cranelift optimizes for speed, allocates registers and generates machine code for a fixed Linux x86-64 target, independent of the evaluator's CPU features.

The [static linker](../crates/native/src/x86_64.rs) resolves local calls and literals using PC-relative relocations. It includes only reachable functions and small fixed routines for process entry, system calls and bulk copying. The resulting [position-independent ELF](../crates/native/src/elf.rs) has a read/execute segment and a non-executable stack. On a cache miss Cranelift runs during evaluation, not inside the generated builder. The builder needs no interpreter, libc or dynamic loader.

On Unix, the evaluator reuses [compiled images](../crates/native/src/cache.rs) across CLI invocations in `$XDG_CACHE_HOME/naktam/images` (default `~/.cache/naktam/images`). Each lookup follows core checking, decoding and native IR validation. The SHA-256 key covers the functions in name order, including parameters, operations and embedded literals, the argv count, the target, backend sources, native crate manifest and `Cargo.lock`. It excludes runtime argument values, including contextual store paths. Changing a flag or path without changing the generated program can therefore reuse an image while still changing the package derivation.

This is a **trusted local compiler cache**, separate from the registration index. Use a cache directory controlled by your account. Entries are private and atomically replaced. A checksum bound to the key detects damaged or misplaced images, not malicious rewrites by the same user. Unavailable caches, malformed entries and images larger than 16 MiB fall back to compilation. You can delete the directory or set `NAKTAM_IMAGE_CACHE=0` to skip both reads and writes. No cache is needed to run a generated executable or evaluate an emitted Nix wrapper.

The operating-system routines are staged Naktam functions, not package-specific compiler primitives:

- [Std.Memory](../Std/Memory.nk) allocates from the process heap and rewinds temporary storage after closed serial steps. [Std.Buffer](../Std/Buffer.nk) stores an address and length, preserving NULs in files and doing non-overlapping replacement without modifying the original.
- [Std.LinuxFile](../Std/LinuxFile.nk) handles rooted paths, short transfers, links and permissions. Its `Descriptor` index separates readers from writers. [Std.Directory](../Std/Directory.nk) copies immediate regular files, excluding names with byte-oriented `*`, `?`, bracket ranges and escapes. It does not implement locale-specific glob classes.
- [Std.LinuxProcess](../Std/LinuxProcess.nk) implements environment overrides, executable lookup without shell fallback, fork/exec, waiting and bounded pools. The child receives the original argv boundaries and only its own environment changes.

The low-level interface is **not memory safe**. Words are 64-bit values with wrapping arithmetic and signed comparisons. Explicit loads, stores and system calls have no bounds, lifetime or effect proofs. The backend validates IR structure, not arbitrary machine program behavior. Use `Std.Build`, `Std.File` and `Std.Process` for checked workspace operations.

### Local names in residual images

The [residual compiler](../crates/eval/src/residual/identity.rs) consistently
renumbers local environment keys before emitting or caching an image.
Source binder numbers depend on the linked declarations, so an unused import
could otherwise change the bytes of an unchanged framed-data builder.
The renaming covers lambda parameters, environment extension and lookup
across all functions in one image. It preserves function indexes, constants,
argument order, erasure masks and dependency selections. Inferred workers
reserve the slots populated by their external capture decoder before assigning
new local names.

[Regression tests](../crates/cli/tests/build.rs) compare images with and
without unused imports, execute explicit and inferred workers, and verify
that changing the computation still changes the image. The
[interchange suite](../tests/objects.sh) compares registered derivations too.
This addresses local-name differences. Rewriting the residual closure
structure may still produce different images even if the results agree.
Existing derivations are unchanged; compiling them again with the corrected
compiler may produce new paths and require a rebuild.

## Trust boundary and limits

Native execution and the Nix backend use the same verified core; `build` can request a single export. **No external proof assistant, generated verifier source or subprocess is used for checking.** `check`, `types`, `eval`, `graph`, `inspect`, `native` and `emit` do not call Nix. `add` registers derivations without building them.

[Verification](../crates/verify/src/lib.rs) has two passes. The elaborator resolves names, infers arguments and discharges obligations. The [core rechecker](../crates/kernel/src/lib.rs) starts again from the prelude and checks declarations in order, without the elaborator's inference solutions or local facts. It checks the actual [core terms](../crates/core/src/term.rs), not the source expressions. Replay also records executable definition order and the input manifest. Neither backend needs source expressions to reconstruct those. Only replay exports `Code`, whose phase excludes unresolved metas, matches and evidence slots. Type annotations retained for lambdas and lists are checked, then ignored by the [evaluator](../crates/eval/src/lib.rs).

Reduced replay checks the bundled prelude, including the proofs behind opaque signatures, and every linked user declaration without residual matches, recursive self-calls, certificate slots or theorem-driven arithmetic conversion. `naktam check --reduced` and `naktam_verify::verify_reduced` remain explicit spellings of the default. **There is no fallback.** The [integration suite](../tests/integration.sh) checks every top-level `tests/*.nk` program and `pkgs/main.nk` in both spellings.

A replay failure can mean the elaborator could not construct the required term. For instance, arithmetic indices can use checked `transport` or `rewrite` applications in either direction, but this search is bounded and does not cross binders. The former `compat` feature, `--compat` option and `verify_compat` API have been removed.

The second pass checks inserted arguments even when a function ignores them. For example, `discard : @{a : Type} -> a -> Nat` cannot take a proof `p : 0 === 0`: the inferred argument `0 === 0` has sort `Prop`, not `Type`. The rechecker also checks erased evidence in its local context, reconstructs recursor layouts, and validates the entry application against the supplied names and object kinds. Only the rechecked definitions and layouts reach `Verified`. A `core check failed` diagnostic points to the declaration that failed replay.

The elaborator's [evidence search](../crates/verify/src/evidence.rs) proposes derivations. [Proof lowering](../crates/verify/src/lower/proofs.rs) expands them before moving branch binders. Replay checks explicit proofs in signatures, constructors, bodies and entry arguments. It does not rerun search. [`All`, `Member` and their proofs](../crates/verify/src/list-proofs.nk) are recursive Naktam definitions checked before their implementations are hidden. Long proofs use groups of up to 16 blocks of 16 elements so that one theorem application can cover 256 positions. Adjacent groups share tails through ordinary let bindings rather than copying each remaining suffix. The kernel checks ordinary applications against the actual list and requested key, without a membership-specific rule. Proof expansion is still bounded.

The [history library](../crates/verify/src/history.nk) builds type selectors and sequences proof continuations for recursive calls on deeper descendants. The compiler stores delayed values and proofs in the same [GADT products](../crates/verify/src/product.nk) used by record literals. It chooses the paths; ordinary application checks the result and child types.

The [inductive rechecker](../crates/kernel/src/data.rs) checks constructor positivity and uniform parameters, then checks the generated eliminator signatures against those constructors. For example, the second recursive hypothesis for `Node l r` must concern `r`. Using `l` twice would give a well-formed type but the wrong induction rule.

`B.allocate evidence` and `B.derive` request a [checked Naktam adapter](../crates/verify/src/build.nk) by its input field names. The adapter projects the specification as a GADT product and supplies an empty environment or absent hash when omitted. The environment crosses the boundary as an ordinary product, including when built with `Std.Record.insert`. The [same layout](../crates/verify/src/layout.nk) that requires `Text` at every cell supplies the labels for the [Naktam key policy](../crates/verify/src/build-policy.nk). The kernel checks those arguments like any other function application. The host still handles output references, concrete hash validation and store operations.

This is a separate typing pass, **not an independently audited proof kernel**. The primitive and host interfaces, conversion, inductive formation and elimination rules remain trusted. Index inversion, coverage and structural descent guide elaboration, not replay. The checker and evaluator have not been formally proved equivalent.

The [core mutation tests](../crates/verify/src/kernel/tests.rs) change terms, types or runtime layouts after successful elaboration and require replay to reject them. Run `cargo test --locked -p naktam-verify kernel::tests`.

The [soundness regression suite](../crates/cli/tests/soundness.rs) pairs invalid programs with accepted examples. Run it with `cargo test --locked -p naktam-cli --test soundness`. Equality retains the type of its operands even when proofs erase to the same runtime value. Inference does not guess a function or record from equal application results or projections alone.

- There is no general tactic engine, unbounded conversion or complete inference. Explicit signatures or motive annotations may be needed. Equality and evidence are deliberately distinct from runtime comparison.
- Inductives support direct, strictly positive recursive fields with uniform parameters. Mutual recursion, higher-order recursive fields, and general well-founded recursion are not supported. Index refinement is conservative. A match that binds a large field (such as an existential `Type`) must have a small result; a type index already determined by the scrutinee introduces no such binding. Naturals and lists retain `foldNat`, `foldList`, `inductNat` and `inductList`.
- Outside bundled `Std.*`, the [source resolver](../crates/db/src/libraries.rs)
  uses importer-relative module paths and explicit local library roots, not
  a package registry. The library map is a workspace input. Discovery reads
  files or uses open buffers; linking resolves the same paths without I/O.
  A module's qualified names come from its path relative to the configured
  library root or entry directory, not the first importer's spelling.
  Incremental checks are cached per importing root, not per expression.
  References cover open projects and their imported files. Incomplete
  documents use best-effort completion.
- Interpolation does not support nested braces. The Nix backend targets `/nix/store`. Static builds support input-addressed and single flat SHA-256 fixed outputs. Generated graphs use content-addressed derivations and require [additional Nix features](../BUILD.md#dynamic-exports-and-selectors). Treat fixed-output builders as trusted code: they can have network access.
