# M12: Bounded replay of nested algebraic laws

All six [M11 substitutions](../../naktam-mathlib/docs/research/MATHLIB-M11.md#replay-limits-worth-preserving-as-reproducers)
now pass separately and together, with both `check` and `check --reduced`.
The [M11 harness](../../naktam-mathlib/tests/check.py) checks the previously
failing forms in both replay modes.

| Reproducer | Result on `d47101d` | Regression fixture |
|---|---|---|
| Construct the additive monoid with a record literal | Core check failure | [RationalSum.sum](../../naktam-mathlib/Algebra/RationalSum.nk) |
| Construct the multiplicative monoid with a record literal | Core check failure | [RationalMul.product](../../naktam-mathlib/Algebra/RationalMul.nk) |
| Project numerator and denominator from the nested product | Elaboration reduction limit | [RationalRing.distribute](../../naktam-mathlib/Algebra/RationalRing.nk) |
| Use `S.relation Q.rationals` instead of `Q.Same` | Core check failure | [Clients.rationalCancel](../../naktam-mathlib/tests/research/m11/Clients.nk) |
| Use `S.relation Z.integers` instead of `Z.Same` | Core check failure | [Clients.integerZero](../../naktam-mathlib/tests/research/m11/Clients.nk) |
| Project `I.ring.group` instead of naming `B.group` | Core check failure | [Clients.integerCancel](../../naktam-mathlib/tests/research/m11/Clients.nk) |

## Diagnosis and design

The two types compared in `rationalCancel` were applications of `Abelian`
with identical arguments except for the relation. Unfolding them expanded
both records of laws. The resulting propositions contain many projections
from symbolic inputs. Each projection uses ordinary elimination; it cannot
pick a branch until its input reveals a constructor. Visiting the suspended
handlers and stuck eliminators repeatedly depleted the budget, leaving
different residual terms on the two sides. Failing to establish conversion
was correct for those residuals. Printing aliases differently or accepting
similar-looking residuals would not fix the underlying problem.

The M11 library workarounds already provided one valid spelling for each
proof. To support the equivalent spellings without changing the submitted
terms, M12 adjusts **when a step is spent** in the shared
[normalizer](../crates/kernel/src/normalize.rs):

- A lambda by itself suspends its body. Visiting it still resolves solved
  metas during elaboration, but does not spend an unfolding step. Applying
  the lambda and comparing bodies under fresh binders still cost work.
- A function type (`Pi`) has no head computation. Both domain and range
  still reduce at increased depth, sharing the caller's remaining steps.
  An intermediate change that only handled lambdas and eliminators passed
  M11 but broke `Std.VerifiedNumeric.semiring`. Treating `Pi` consistently
  restored the existing numeric projection test without changing `Std`.
- A direct, saturated non-fold eliminator first reduces the scrutinee.
  If budget remains and `reduce_recursor` selects a branch, charge the
  selection, append all trailing arguments and reduce the result. Otherwise
  preserve the application, reducing the remaining arguments under the
  same budget. A nullary branch may itself compute, so do not force unused
  handlers before selection.

## Conversion and formal review

This changes which existing reductions fit, not the equations or the
4,096-step and depth-96 bounds. It does **not** bound the total cost of a
traversal by 4,096 operations. No fuel reset, second acceptance pass,
record-specific operation, equality shortcut or inference hook was added.
Fold adapters and compact operations are unchanged. The elaborator and
kernel still have separate environments. See the [rule inventory](../crates/kernel/AUDIT.md)
and [trust boundary](../crates/verify/TRUST.md#frozen-interface-kernel-xxxii).
Neither the frozen interface nor the assumptions snapshot changed.

- The standalone kernel tests use a one-step budget. They check that the
  domain cannot leave a fresh budget for the range, a stuck projection
  retains distinct handlers, and a trailing argument can still compute.
  Let unfolding, selection and applying the result each consume a step.
  Exhausting the budget between them keeps the entire pending application.
- Two additional [Rust/Lean comparisons](../crates/verify/src/kernel/crosscheck.rs)
  stop nested projections on an unknown outer record. Rust checks that the
  two open terms retain the input and do not convert to each other. After
  substituting a constructor, the resumed results are compared with the
  existing Lean `Rows.copy` model. This tests the computed fields; it is
  not a Lean proof of Rust's fuel accounting.
- A new negative client changes the additive identity to one while using
  the projected relation and `I.ring.group`. Its inverse law fails (1,329
  bytes of reduced diagnostics). The earlier controls for wrong operations,
  relations, evidence and equality
  of representatives remain in place. The long-alias diagnostic still
  rejects an unfolding that exceeds the depth bound.

## Measurements

Five rotating runs per column, fresh Linux x86-64 debug `check --reduced`
processes including imports. Times are medians in milliseconds. The last
column is the maximum child RSS in KiB for the new forms. Other tests were
running, so compare the two compilers on the **same source** rather than
inferring a speedup from a single timing.

| Module | M11, old forms | M12, old forms | M12, new forms | Peak KiB |
|---|---:|---:|---:|---:|
| RationalSum | 1,880.1 | 1,644.1 | 1,712.3 | 27,332 |
| RationalMul | 1,643.1 | 1,583.6 | 1,669.1 | 27,928 |
| RationalRing | 2,665.3 | 2,590.1 | 2,721.4 | 29,292 |
| Clients | 3,606.7 | 3,492.5 | 3,919.2 | 39,084 |

The new forms add no explicit hidden applications, positional projections
or proof wrappers. In a temporary copy the [M10 record variant](../../naktam-mathlib/docs/research/MATHLIB-M10.md#representation-cost)
also passed both modes through `Client.nk` and evaluated to the original
seven decision tags. The checked-in M10 representation is unchanged.

The baseline probes and 13 unchanged external Mathlib modules passed. The
module checks took 104.628 s in total with peak child RSS 291,584 KiB.
Three alternating checks of `GroupTheory` initially showed an 11.5% increase.
Six more per compiler with the starting order reversed gave medians of
1,717.9 and 1,728.5 ms (+0.6%). For `FieldTheory` the three-run medians
were 20,297.6 and 20,543.7 ms (+1.2%). The new combined `Clients` source
also took 12.2% longer than the original source on M12 in the table. In a
second three-run comparison that difference was 8.4% (3,538.7 vs 3,836.9
ms), with no single client substitution above 3%. There was no repeatable
slowdown over 10% on identical inputs.

`make verify` passed, including workspace, integration, object and kernel
boundary tests, the audit of 1,603 Lean theorems and definitions, all
8,109 Rust/Lean comparisons and formatting checks.

## Reproduce

The benchmark commands below refer to the M12 checkpoint before the separate
Mathlib repository. For the current layout, run `make verify` and
`make test-mathlib MATHLIB=../naktam-mathlib`.

```sh
nix develop .#formal -c cargo build --locked --workspace
nix develop .#formal -c python3 tests/m11.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
nix develop .#formal -c env RUST_TEST_THREADS=4 make verify
```

For the original forms, extract `tests/m11/` from `d47101d` into a temporary
directory. Pass `--library Setoids=tests/setoids --library Numbers=tests/m10`
when checking its modules from the repository root. To isolate a change,
apply just one of the six substitutions listed above to that copy.
