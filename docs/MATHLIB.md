# Mathematics and the standard library

Naktam bundles reusable mathematical programming foundations in `Std`.
Higher-level mathematics lives in the independent `naktam-mathlib` repository.
The compiler checks source imports from either location with the same replay
rules. A Mathlib checkout is optional for compiler development and use.

## What stays in Std

The existing logic, equality, relations, decisions, natural arithmetic, order,
collections, algebraic operations, and verified numeric interfaces remain in
`Std`. The mathematical research also contributed the following modules.

| Module | Purpose |
|---|---|
| `Std/Polynomial.nk` | Ascending coefficient-list addition, scaling, negation, multiplication, and composition |
| `Std/Setoid.nk` | An explicit equivalence relation and its laws |
| `Std/Respectful.nk` | Unary and binary congruence and composition |
| `Std/SetoidMap.nk` | Functions packaged with their respectfulness proofs |
| `Std/NatLaws.nk` | Natural positivity, cancellation, and rearrangement lemmas |
| `Std/Integer.nk` | Difference-pair integers, arithmetic, and decidable setoid equality |
| `Std/IntegerScale.nk` | Scaling laws for integer representations |
| `Std/Rational.nk` | Positive-denominator fractions, arithmetic, and decidable setoid equality |
| `Std/RationalLaws.nk` | Addition and multiplication respect rational equality |

`Std.Polynomial.compose d outer inner` substitutes `inner` into `outer`.
The Horner step adds `[c]` to the product of the accumulated list and `inner`.
The evaluation theorem in Mathlib assumes a commutative ring. For example,
composing `[1,2,3]` with `[2,1]` over `Std.Numeric.nat` yields `[17,14,3]`.

Integer and rational representations are noncanonical. Use their `Same`
relations for mathematical equality. Raw equality retains representation
information. The standard library introduces no quotient semantics.

These definitions are embedded source modules and need no external source
mapping. For example, an integer-to-rational map uses only bundled modules.

```haskell
!{ Z = "Std/Integer.nk", Q = "Std/Rational.nk", M = "Std/SetoidMap.nk" }

embedding : M.Map Z.integers Q.rationals
embedding = M.make Z.integers Q.rationals Q.whole Q.wholeRespect
```

## What lives in Mathlib

Mathlib owns relation-indexed ring and field laws, rational inverse and division
theorems, multiplicative apartness, topology, category theory, mathematical
examples, and the mathematical research fixtures and reports through M21. Its imports use
`Mathlib/...` and `Std/...`. Its public paths describe their subject.

```haskell
!{ Q = "Std/Rational.nk", F = "Mathlib/Numbers/RationalField.nk",
   RF = "Mathlib/Numbers/RationalDivision.nk" }

sameReciprocal : (x : Q.Rat) -> (y : Q.Rat) -> Q.Same x y
               -> Q.Same (RF.totalInverse x) (RF.totalInverse y)
sameReciprocal = F.inverseRespect
```

The executable examples are in the separate repository. Import modules with
ordinary import bindings and map that checkout explicitly.

```sh
naktam check ../naktam-mathlib/tests/research/m21/Client.nk \
  --library Mathlib=../naktam-mathlib
naktam check --reduced ../naktam-mathlib/tests/research/m21/Client.nk \
  --library Mathlib=../naktam-mathlib
```

The original thirteen root modules in Mathlib remain a checksum-verified
compatibility corpus. Historical M reports are in its `docs/research`
directory. The [M12 kernel review](MATHLIB-M12.md) remains with the compiler.

## Verification ownership

`make verify` checks the compiler, embedded `Std`, self-contained elaboration
probes, construction behavior, and formal cross-checks without loading Mathlib.
`tests/math-foundations.py` checks the promoted standard modules, isolated
clients, invalid evidence, and default and reduced replay from a temporary
working directory.

The separate Mathlib checker owns its positive clients, rejection controls,
known replay limitations, evaluations, and corpus checksums. Run it explicitly
against a built compiler.

```sh
nix develop .#formal -c make verify
nix develop .#formal -c make test-mathlib MATHLIB=../naktam-mathlib
```

This migration changes source ownership and import paths. It does not add
syntax, kernel rules, axioms, or a package downloader. The source tree split is
recorded in Mathlib's `tests/migration.json`.

## Split validation

The split passed full `make verify`, including the Rust suite, isolated
standard-library clients, construction interchange, the Lean audit, and all
8,109 Rust/Lean cross-check cases. The separate Mathlib suite checked all
110 modules in default and reduced replay, verified eleven client evaluations,
and preserved all thirteen original corpus hashes. A relocated temporary copy
also checked and evaluated the M21 client using only an explicitly selected
Naktam executable and its own Mathlib source root.
