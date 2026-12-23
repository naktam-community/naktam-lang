# Mathlib baseline: 08b3471

Linux x86-64, debug profile, locked dependencies, Rust toolchain from
`.#formal`. Use an independent compiler build, not the binary from an
uncommitted checkout. The probes create temporary sibling modules and need
no external Mathlib. Adding `--library` also measures the sibling project.

```sh
nix develop .#formal -c cargo build --locked --workspace
# On the baseline, or set NAKTAM to an absolute path to a baseline binary:
nix develop .#formal -c python3 tests/mathlib.py --baseline --library ../naktam-mathlib
# Current branch: R02, R03 and the inferred R07 variants must now succeed.
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
NAKTAM="$PWD/target/debug/naktam" bash ../naktam-mathlib/check.sh
```

## Minimal cases

See [the complete sources and assertions](../tests/mathlib.py). The three
forms of double-negation elimination for decidable propositions share a
signature. Only the position of the matching lambda changes.

| ID | Observed on baseline | Classification |
|---|---|---|
| R01 | Direct matching lambda passes | Control |
| R02 | Applied match fails: residual pattern in reduced replay | Lowering defect |
| R03 | Annotated local match fails the same way | Lowering defect |
| R04 | `Sigma` alias to expanded type passes | Broader alias complaint unconfirmed |
| R05 | Local inverse helper equals projection by `Refl` | Control |
| R06 | Same after sibling import | Broader transparency complaint unconfirmed |
| R07 | Expected `List Nat` determines hidden argument to `empty` | Control, not a test of higher-order unification |
| R07-intro | `L.exists 3 Refl` fails against `L.Exists @{Nat} (n => n === 3)`; explicit application passes | Missing predicate inference |
| R07-elim | `L.existsElim e k` fails for `e : L.Exists p`; explicit application passes | Missing predicate inference |
| R08 | `o u` does not convert to `o (x => u x)` | No function eta here |
| R09 | Earlier label `one` is unknown in law field | Record elaboration limitation |
| R10 | `{ obj : Type }` rejected | Small-field restriction |
| R11 | `Refl` does not equate arbitrary proofs | No definitional proof irrelevance here |
| R12 | Two same-tier dictionaries rejected as ambiguous | Intended resolution policy |
| R13 | 256-field mismatch rejected; 3,050 bytes of stderr | Diagnostic stress sample, not a reproduction of a 100 KiB error |

## External corpus

One fresh CLI process per module in `check.sh` order, including import
checking. All 13 passed. Wall time in seconds, with other test workloads
running; this is a reference observation, not a performance threshold.

| Module | Seconds | Module | Seconds |
|---|---:|---|---:|
| Logic | 0.265 | NatTheory | 0.361 |
| GroupTheory | 1.677 | GroupHom | 2.208 |
| RingTheory | 31.248 | Apartness | 0.459 |
| FieldTheory | 18.528 | OrderTheory | 0.354 |
| LatticeTheory | 1.758 | SetTheory | 0.393 |
| CategoryTheory | 4.810 | Topology | 0.332 |
| Examples | 58.856 | **Total** | **121.248** |

Peak child RSS: 291,676 KiB. The original sources have 236 `@{` markers,
including an estimated 60 explicit hidden applications after excluding typed
binders and hidden lambdas. There are 30 `fst` and 32 `snd` tokens, four
`{ proof = ... }` branches and two `.proof` projections (in `Logic` and
`Apartness`). These counts are lexical, excluding line comments; they are
not a claim that every use is redundant.

`make test`, `make kernel-boundary` and `make formal` passed at the baseline.

## M1 comparison

R01, R02 and R03 now pass with both `check` and `check --reduced`. No other
probe changed status. All 13 original modules passed again in 114.722 s
with peak child RSS 291,624 KiB. The runs overlapped other tests, so the
timing difference does not establish a speedup. In temporary copies, both
`Logic.stableDec` and `Apartness.notEqCotrans` also checked in both modes
after removing the proof records, projections and unused `Wrap` definition
and export. The original corpus was not changed.

The [regression fixture](../tests/decision-proofs.nk) distinguishes a
fixed parameter (`Dec`) from a varying index (`Decision`). An embedded
match on `Decision p` can select a proof of an independent `q`. When the
result depends on the index and the context contains `nn : (p -> Void) -> Void`,
the direct `indexed` proof passes, but the following variant still needs
generalization of the index and the captured hypothesis together:

```haskell
indexed = p => d => nn => (\{ Accept h => h; Deny nh => nn nh p; }) d
```

This variant now fails at the source expression rather than in replay.
Treat generalization of captured indices separately from the callback
result-sort fix. No new elimination principle was introduced.

`nix develop .#formal -c env RUST_TEST_THREADS=4 make verify` passed,
including integration and object tests, kernel-boundary checks, the formal
audit and 8,107 matching Rust/Lean cases. A prior parallel run hit an OS
`Text file busy` error starting a native test builder. The build tests also
passed in isolation with one test thread. No kernel, core term, grammar,
trusted signature or formal model changes were required.

## M2 comparison

At `4d0e3f7`, R07-intro and R07-elim pass with inferred as well as
explicit predicates, both normally and with `--reduced`. The probes
import ordinary sibling definitions rather than compiler-recognized
existentials. R08 still rejects function eta. No conversion or kernel
rule changed.

In temporary copies of the external modules, these substitutions removed
four explicit hidden applications (60 to 56 by the baseline count):

| Module | Before | After |
|---|---|---|
| Logic | `exists @{a} @{p} x h` | `exists x h` |
| Examples | `L.exists @{Nat} @{n => n === 3} 3 Refl` | `L.exists 3 Refl` |

Both copies and a separate client using `L.existsElim e k` passed in
both checking modes. The [inference tests](../crates/cli/tests/inference.rs)
cover dependent pairs behind aliases and record projections, a local
binding, precedence of a direct family argument, and negative cases for
false witnesses, conflicting predicates, single samples and escaping
variables. A verifier test also checks that two unknown predicates are
not solved in terms of one another.

The unchanged corpus passed 13/13, with peak child RSS 291,440 KiB.
The first run took 141.758 s while other checks were running, above the
10% investigation threshold relative to M1. A follow-up started the M1
and M2 binaries together for each module and waited for both before the
next module. Summed wall times were 120.725 s (M1) and 119.519 s (M2).
`RingTheory` took 46.365 s and 46.670 s respectively. The slowdown did
not reproduce across the full corpus; these observations are not evidence
of a speedup.

`nix develop .#formal -c env RUST_TEST_THREADS=4 make verify` passed:
436 workspace tests, integration and object suites, kernel boundary,
formal audit, 8,107 matching Rust/Lean cases and formatting. The ignored
workspace fixture generator ran separately as part of the cross-check.

## M3 comparison

R13 now has a second case, R13-wide. The program expects a `Nat` but
returns a record parameter. The harness checks the rejection reason, the
source line and the 8 KiB budget, and requires the full field list in
`--verbose` mode. These byte counts include the CLI prefix and caret and
use `/dev/stdin` for a constant path (the harness uses temporary filenames).

| Record width | M2 | M3 default | M3 verbose |
|---|---:|---:|---:|
| 256 fields | 3,054 | 130 | 3,054 |
| 1,024 fields | 12,294 | 131 | 12,294 |

For a client returning `G.GroupOps Bool` where `G.GroupOps Nat` is
required, the mismatch names both imported aliases and identifies
`.inv.domain: expected Nat, found Bool`. No change to imports or conversion
was needed. The [diagnostic tests](../crates/cli/tests/diagnostics.rs)
include nested fields, shadowed names, a long alias chain, unavailable
dictionaries, implicit constraints, source spans and a long UTF-8 line.
The editor also tests that a shortened message preserves UTF-16 positions.

All 13 unmodified Mathlib modules and the updated probes passed at
`37e3111`. `nix develop .#formal -c env RUST_TEST_THREADS=4 make verify`
passed (444 workspace tests, integration and object suites, kernel
boundary, formal audit, 8,107 matching Rust/Lean cases and formatting).
The ignored workspace fixture generator ran in the cross-check. The
package-role suite caught a missing executable name in an early version;
the final renderer keeps short type expansions along with the field path.
