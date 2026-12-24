# M13: Constructive rational field operations

M13 adds reciprocals and division to the M10 rational setoid using only
checked Naktam definitions and proofs. No compiler, trusted replay rule,
primitive, axiom, or external source changed.

## Construction

A reciprocal needs more than the proposition that a rational is not equivalent
to zero: the result has to be computed from a numerator magnitude. `Nonzero`
is therefore data indexed by a rational, with two constructors:

- `Positive m` contains `Positive m` evidence and a proof that the rational's
  integer numerator is setoid-equal to `m`.
- `Negative m` contains the corresponding evidence for numerator `-m`.

`Magnitude.nk` computes a zero/positive/negative decomposition of the raw
integer difference while retaining positive magnitude evidence. `Inverse.nk`
then gives a reciprocal by swapping the denominator and numerator magnitude,
with the sign preserved. Its `inverseLaw` is proved by transporting the
integer product calculation in `Products.nk` across representative equality.
A `ZeroDecision` is constructive data: either the rational is setoid-equal to
zero, or it carries a `Nonzero` witness.

`Field.nk` is a generic setoid-level package for a commutative ring together
with a supplied nonzero predicate and inverse. Its cancellation argument proves
uniqueness of an inverse from associativity, commutativity, the unit law, and
respectfulness. The rational reciprocal's respectfulness uses that uniqueness;
division respectfulness then follows from multiplication respectfulness. This
keeps the computational operation and its proof obligations explicit rather
than importing quotient or field semantics into the language.

The client checks reciprocals `1/2 -> 2` and `-1/3 -> -3`, proves the product
inverse law for `1/2`, and checks `3 / (1/2) -> 6`. Evaluating the client gives:

```text
[True, True, True, True]
```

A negative control attempts to construct `Nonzero` evidence for zero using a
positive numerator of one; both ordinary and reduced replay reject the invalid
evidence. This exercises the important boundary directly: there is no
reciprocal constructor for zero, and no elimination of a `Prop` refutation
into a rational value.

## Verification and measurements

The M13 harness checks all six modules in both default and reduced replay,
checks the evaluation output, and runs the zero-evidence negative control. It
is wired into `tests/integration.sh`.

Three `check --reduced` runs per module on the local debug build had the
following median wall-clock times and maximum child RSS (Linux x86-64):

| Module | Median | Peak RSS |
| --- | ---: | ---: |
| Magnitude | 466.1 ms | 23,288 KiB |
| Products | 1,007.8 ms | 26,488 KiB |
| Field | 470.6 ms | 22,576 KiB |
| Inverse | 2,398.3 ms | 37,496 KiB |
| RationalField | 3,997.9 ms | 38,756 KiB |
| Client | 2,416.3 ms | 37,624 KiB |

These are per-process module checks, including imported dependencies, and are
baseline measurements rather than a claim of a speedup. The small library is
proof-heavy and nested imports dominate several totals.
