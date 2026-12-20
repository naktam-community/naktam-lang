# Rust reduction roadmap

**Last completed: Kernel XVII (`6b22345`). Next: Kernel XVIII, not started.**

The goal is a small logical kernel, not the fewest Rust lines. Measure what
Rust can make replay accept. Track runtime behavior separately: removing an
execution-time recognizer does not necessarily reduce logical trust. See the
[trust inventory](crates/verify/TRUST.md) for the current boundary and the
[Lean development](formal/README.md) for what has actually been proved.

## Resume here

- `296e559` (XIII–XVI): arithmetic and list computation contracts, checked
  length specialization and bootstrap-derived equality erasure layouts.
- `6b22345` (XVII): [executable export](crates/core/src/term.rs) records
  unused arguments. The [evaluator](crates/eval/src/lib.rs) reads closure
  metadata rather than scanning recursive handler bodies.
- XVII verification baseline: 254 Rust workspace tests passed, 21 Naktam
  test programs, 7,083 Rust/Lean cases agreed and 1,373 Lean definitions
  and theorems audited. Full gate: `nix develop .#formal -c make verify`.

**XVIII first task:** inspect `substitution_payload()` in `Machine::eval` and
`Term::into_code`. Move erasure of the saturated private `#subst` application
into executable export. Keep replay checking every operand and export rejecting
residual draft terms even inside erased operands. Preserve payload evaluation,
partial applications of checked wrappers and ordinary argument evaluation.
Erased indices must not create derivation nodes. Start with the
[transport regressions](crates/cli/tests/transport.rs) and the
[erasure model](formal/Naktam/Erasure.lean).

## Proposed milestones

Allow roughly **10–15 more milestones** for the practical goal. The numbering
below is provisional. Reassess at XXIV; combine or drop steps that would only
move complexity around. Records and schemas may need additional design work.

### 1. Simplify execution

- [ ] XVIII — Move private substitution erasure into executable export.
- [ ] XIX — Consolidate executable operation dispatch and checked host layouts.
- [ ] XX — Separate generic elimination from compact representation optimizations.

### 2. Reduce trusted computation

- [ ] XXI — Consolidate compact arithmetic computation contracts.
- [ ] XXII — Generalize compact list computation contracts.
- [ ] XXIII — Separate logical conversion from representation-specific optimizations.
- [ ] XXIV — Reduce duplicated normalization and execution rules. **Audit progress and revise the plan.**

### 3. Minimize compiler-supported operations

- [ ] XXV — Reduce primitive record and schema operations.
- [ ] XXVI — Move remaining known-map policy into checked Naktam.
- [ ] XXVII — Minimize text and comparison primitives.
- [ ] XXVIII — Consolidate the host interface and its assumptions.

### 4. Establish the kernel boundary

- [ ] XXIX — Physically isolate the logical kernel from elaboration.
- [ ] XXX — Audit every remaining trusted Rust rule.
- [ ] XXXI — Expand formal correspondence across the remaining logical fragment.
- [ ] XXXII — Freeze the minimal kernel interface and add regression checks against expansion.

## How to assess each milestone

Record before/after counts or named changes for **trusted Rust rules, assumed
primitive signatures, library-specific Rust recognizers, trusted compact
shortcuts, operations implemented entirely in checked Naktam, and corresponding
Lean proofs**. Distinguish rules removed from rules relocated. A checked
specification alone does not remove a shortcut from the trusted base if replay
still relies on it. Prefer deletion when no replacement is needed.

Update the trust inventory, add relevant regressions and Rust/Lean comparisons,
run the verification gate and advance the resume point above. Follow
[AGENTS.md](AGENTS.md): no new keywords; prefer existing expressions and checked
library functions. Discuss breaking grammar changes before migrations.

**Provisional finish line:** replay owns the logical rules for sorts, dependent
functions, inductives, elimination, equality and conversion. Any remaining
representation shortcuts or host assumptions are explicit, justified and
regression-tested. New library policy should not require new kernel rules.
Parsing, elaboration, editor support, efficient storage, native compilation
and Nix integration can remain in Rust. A machine-checked proof of the entire
Rust implementation is a separate research project, not a condition for XXXII.
