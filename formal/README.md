# Naktam in Lean

This is an independent reference checker for the **pure logical fragment** of
Naktam. Its input is a core judgment, not source code. The principal result is
[`check_sound`](Naktam/Checker.lean): for any conversion budget and depth, if
`check fuel depth Γ t a` returns `true`, then `HasType Γ t a`. The judgment is
[defined separately](Naktam/Typing.lean), without invoking either checker.
No generated Rust or Lean code is used by the other implementation.

## Run from the repository root

```sh
nix develop .#formal -c make formal      # build proofs, audit, run examples
nix develop .#formal -c make crosscheck  # also compare Rust and Lean
nix develop .#formal -c make verify      # also run make test and rustfmt
```

The optional shell gets Lean 4.35.0 from the repository's locked nixpkgs.
`lean-toolchain` pins the same version for Lake users. The project has no
third-party Lean libraries. In the formal shell, `cd formal && lake build`
checks the library alone. [Regression.lean](../tests/formal/Regression.lean)
shows how to construct and check a term. For example, the polymorphic identity
has a hidden type argument and a visible value argument:

```lean
import Naktam
open Naktam Term
#guard check 8 64 empty (.lam (.lam (.var 0)))
  (.pi .implicit (.sort .type) (.pi .explicit (.var 0) (.var 1)))
```

The two occurrences of the type parameter are at different distances from
their binder. Even an anonymous arrow shifts the surrounding slots. Rust
instead uses fresh identities, with ID zero reserved for anonymous products.

## What the proofs establish

- **Binders.** [Syntax](Naktam/Syntax.lean) and
  [substitution](Naktam/Substitution.lean) use simultaneous replacements.
  Under a binder, slot zero stays fixed and every replacement shifts. The
  composition and instantiation laws hold for open terms, not only closed
  arguments. [Weakening and typed substitution](Naktam/Preservation.lean)
  preserve the entire dependent judgment. `check_closed` rules out free
  locals in both halves of a successful empty-context judgment.
- **Conversion.** [Reduction](Naktam/Reduction.lean) is compatible beta
  contraction and annotation removal. `Converts` means having a common
  reduct. [Parallel reduction](Naktam/Confluence.lean) proves confluence and
  hence transitivity, without assuming normalization. The executable
  [conversion test](Naktam/Conversion.lean) compares the actual residuals
  after at most `fuel` complete developments. Running out of fuel is not an
  equality rule. `depth` separately bounds bidirectional checking.
- **Typing.** [Beta inversion](Naktam/Beta.lean) handles a lambda checked by
  conversion. [Preservation and regularity](Naktam/Soundness.lean) show that
  every modeled reduction preserves typing and, in a well-formed context,
  every assigned type is either the internal classifier or itself has a sort.
  Application requires a formed range before substitution. The checker
  constructs derivations on success; Lean erases those proofs at execution.
- **Universes.** [Sort inversion](Naktam/Universe.lean) excludes a type for
  `#Kind`. `no_resize` applies even to expressions convertible to `Type`.
  `small_product` excludes such ranges and allows such domains in small
  products only with propositional result. Evidence domains must have sort
  `Prop`. This does **not** prove consistency, canonicity, or termination of
  all typable terms.
- **Equality.** The calculus has typed equality, reflexivity by conversion,
  and substitution through a `Prop`- or `Type`-valued family. The
  [certificate checker](Naktam/Evidence.lean) expands local slots, reflexivity,
  directed substitutions and explicit proofs. It checks both the sort of the
  goal and the expanded witness. `Evidence.sound` does not trust expansion,
  theorem selection, or a claimed conclusion. `motive_typed` checks the
  generated equality motive by weakening. `subst_typed` permits any formed
  carrier for a `Prop` motive without resizing it. Computational transport
  still needs a small type or `Type` itself. `trace_iff` proves equivalence
  between carrying the previous proposition and retaining all witnesses in
  a run of specialized nondependent theorem applications. `Run.expand`
  gives the ordinary nested application derivation. This is a separate model; the Rust
  kernel checks explicit proof terms only.
- **Computation.** [Erasure](Naktam/Erasure.lean) commutes with instantiation.
  In the pure call-by-name semantics, `erase_observation` proves that the
  original and erased terms evaluate to exactly the same natural literals,
  in both directions. Transport evaluates its payload, not the witness.
  For a wrapper whose erasure projects the final argument, `Payload.partial_apply`
  proves that supplying a prefix leaves the remaining projection without
  evaluating those arguments. `Payload.observation` proves the saturated call
  has exactly the payload's literal results. `Handler.partial_apply` proves
  that after supplying the preceding fields, substituting any two values
  for an unused argument gives identical bodies, even in a closure with
  captured variables. `Handler.observation` therefore permits replacing an
  unused recursive result with a placeholder without changing the possible
  results of the application. These are not rules of `Red`
  or proofs about effects in the Rust evaluator.

## Separate representation results

These use the logical judgments where applicable, but are **not** extra
constructors or reduction rules in `HasType`.

| Model | Guarantee | Boundary |
| --- | --- | --- |
| [Arithmetic](Naktam/Arithmetic.lean) | All four `lower_*` theorems relate the recursor and recursive bodies. Addition, truncated subtraction and multiplication agree with natural operations. `compact_correct` covers every quotient state, including countdowns beyond the divisor and rejection of zero; `divide_correct` specializes the initial state. | Handwritten models of [naturals.nk](../crates/verify/src/naturals.nk), [arithmetic.nk](../crates/verify/src/arithmetic.nk) and [compact.rs](../crates/core/src/compact.rs), not a verification of `BigUint` or bootstrap recognition. |
| [Open arithmetic](Naktam/Laws.lean) | `step_sound` proves the seven binary [constructor equations](../crates/verify/src/natural-steps.nk) preserve denotation. The six library simplifications separately preserve denotation under every assignment. `transportIndex_roundtrip` proves that transporting an indexed payload via a common simplified index and back returns the original value. | A semantic model, not a contraction in `Red` or a proof of the Rust matcher or witness generation. |
| [Inductives](Naktam/Inductive.lean) | `accepts_sound` checks constructor tags, arities, small closed fields and direct positive recursive slots. Nonempty child paths strictly decrease and preserve validity. `eliminate` implements dependent recursion on those children. `familySignature_kind` proves formation of the fixed `Type` and `Nat -> Type` signatures, with fields before child hypotheses. `indexedSignature_kind` covers a Nat-indexed base/step family with a hidden child index. Given typed handlers, `family_no_resize` and `familyTable_no_resize` exclude a result convertible to `Type`, including at every table index. `fold_node` derives fold by replacing each recursive field with its corresponding hypothesis. `coverage` gives a matching arm for every valid constructor. `select_compiled` and `dispatch_node` show that using the reordered handler table in the eliminator agrees with tag lookup, without inspecting recursive results. | Apart from the indexed signature example, non-indexed families after parameter specialization, flat constructor patterns with catch-alls. Not Rust's index inversion, dependent fields, nested coverage matrix, arbitrary recursive bodies or user-supplied motives. |
| [Nested index proofs](Naktam/Inductive.lean) | `Indexed.select_payload` proves that passing cancelled index equalities through nested splits preserves the leaf payload at any depth and positive literal step size. | A separate indexed spine model, not a proof of the Rust matrix compiler or general index inversion. |
| [Descendant history](Naktam/History.lean) | `history_read` and `Dependent.history_read` prove that a table built by `eliminate` with suffix-closed keys returns the descendant's own result at every requested path that matched. `compileTypes_select` relates the two suspended arguments of `push` to list lookup. `selectType_history` relates the nested Nat selector to integer slots for matched paths. The dependent version compares both the selected node and its result at that node's type. `ProofHistory.induction` shows how to combine the finitely many child tables under a proposition-valued continuation without extracting data from a proof. | The value model has no explicit family indices. Not a proof of Rust's path discovery, record or selector encoding, or matrix specialization. |
| [Lists](Naktam/Lists.lean) | Expansion of a well-typed list is a valid constructor tree. The derived fold agrees with `foldr` for every step and base. `loop_of_contract` proves zipped comparison agrees with any worker satisfying the [four modeled equations](../crates/verify/src/pairs-steps.nk). `length_of_contract` justifies comparing lengths whenever the callback always succeeds. `guarded_correct` covers the wrapper including stuck results. | Does not verify Rust contract validation, runtime allocation, sharing or callback effects. |
| [Rows](Naktam/Rows.lean) | Field-by-field typing and absence are preserved by selection with renaming and right-biased overlay. Projection returns a typed value and a field cannot hide `Type` behind conversion. | Finite association lists observed by lookup, not symbolic rows, key ordering, maps, thunks or host inputs. |

## Trust and correspondence

[Audit.lean](Audit.lean) prints dependencies of the principal results and
checks theorems and definitions in the imported `Naktam` modules, including
private helpers. It rejects new axioms and dependencies other than Lean's
propositional extensionality (`propext`) and quotient soundness (`Quot.sound`).
Warnings are errors. No proof uses `sorry`, classical choice, or an oracle for
native evaluation. Checking the proofs relies on Lean's kernel and the
integrity of the toolchain and imported artifacts. Running the executable
tests also relies on Lean execution, the test harness and the Rust toolchain.

[Canonical.lean](Naktam/Canonical.lean) defines the postfix representation of
`Term` and proves decoding after encoding is the identity, hence encoding is
injective. Rust's `Term::canonical` uses the same scope traversal as `closed`:
local IDs become outward distances (including anonymous arrows), names are
ignored, spines emit binary applications, and saturated `=` and `#subst` have
dedicated opcodes. Other globals must be resolved against the modeled signature.
An unsupported extension fails projection, not replay. The theorem concerns
typed opcodes in Lean, **not** the Rust traversal or textual tokenization.

The [Rust test](../crates/verify/src/kernel/crosscheck.rs) runs the actual
kernel on closed judgments, including the elaborated `cast`, `transport` and
`rewrite` definitions and malformed variants of core terms. It converts
binder identities to de Bruijn slots, flattens curried applications into
postfix data, and emits the decisions. [Crosscheck.lean](../tests/formal/Crosscheck.lean)
parses that data, rejects malformed cases and compares the independent
results. Lean recomputes argument usage by de Bruijn index and compares it
with all eight bits exported by Rust for each fixture. These include every
subset of the three list-step binders, occurrences in annotations and product
types, interrupted lambda prefixes and the projected equality wrappers.
It also compares open substitutions with colliding IDs, equality
proofs (explicit terms in Rust, expanded evidence in Lean), symbolic pattern
selection including overlapping and unmatched operands, arithmetic including
multi-word integers, row lookups and flat `Nat` coverage. For open arithmetic
it compares one replay step before further normalization, including stuck
applications, with `NatSucc x` and `x + 1` encoded alike. For a binary tree with
an intervening `Nat` payload, Lean reconstructs both private family signatures
and compares them with the Rust proposals, including altered domains and results.
The dependent transport cases use Rust-generated terms in both directions and
corrupt witnesses or payloads. Projection abstracts `n - n` as a neutral `i`
and `subtractSelf n` as a hypothesis `i === 0`, expanding the checked transport
and symmetry bodies. This tests the dependent application, not the arithmetic
proof itself.

For all five forward and inverse equality wrappers, Lean type-checks the
projected body and compares its erasure with the projection specified by
the Rust layout. The fixtures also try one fewer and one more erased argument.

Arithmetic cases exercise the Rust dispatcher as well as
compact operations, with an additional unoptimized recursor comparison for
small inputs. List cases exercise a position-sensitive derived fold, the
comparison worker with both variable and constant tests, the separate
`sameLength` shortcut and the guarded wrapper.
The exporter runs each comparison with and without the shortcut on prefixes
containing success, failure and stuck tests. For a stuck result it checks
that ordinary elimination blocks on the unknown head and the compact path
retains the worker application.
The `stride` cases also check real Rust lowering of overlapping list patterns
and a recursive call three tails down against direct Lean equations. The
exporter requires a checked `recList` body without a self-reference or residual
match. The vector cases compare a pairwise swap using dependent history and
a tail operation using successor transport against plain Lean lists. The Rust
exporter checks the hidden length at every constructor. The temporary file is not Lean source. The exporter is built
only for tests, and its ignored test is explicitly selected by `make crosscheck`.

The history fixtures also check the expanded types and bodies of `Hidden`,
`hide` and `bind`. For [Indexed](../tests/families.nk) the exporter reads
slots 0, 1, 2 and 99 directly from the generated family table for depths
0–10, including missing children and out-of-range queries. Lean computes the
expected entries from the source recurrence, not from the generated body.

**Agreement is finite testing, not a refinement theorem.** The Rust encoder and text protocol are
not verified. No claim is made that all Rust-accepted programs translate or
that all valid derivations are recognized. In particular the checker does
not load environments of global declarations, unfold libraries, replay
compressed theorem runs, or treat `#Kind` as an equality carrier. Some
immediate lambda applications need a synthesizable body. Rejection can also
reflect a budget limit. The model does not prove Rust replay, source
elaboration, the lazy evaluator, native compilation, Nix or external builds
correct. The [production trust inventory](../crates/verify/TRUST.md) is
unchanged by these proofs.
