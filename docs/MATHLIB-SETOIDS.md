# M6: setoids and respectful maps without quotient semantics

M6 uses existing dependent pairs and propositions to represent equivalence
relations. It does not add quotient types, proof irrelevance, function
extensionality, or a new equality rule.

## Setoids

[Setoid.nk](../tests/setoids/Setoid.nk) defines a setoid as a carrier's
relation plus an ordinary proof that the relation is an equivalence:

```haskell
Setoid : Type -> Type
Setoid = a => Sigma (a -> a -> Prop) (r => R.Equivalence r)
```

The relation, its proof, and the three projections are ordinary functions.
The original `make` used an expanded `Sigma` annotation to avoid the M4
alias-constructor issue. Since [M8](MATHLIB-M8.md) it constructs `Pair r proof`
directly at `Setoid a`, with the same representation checked by the kernel.

A concrete setoid can use an observation relation instead of equality. The
example uses parity on natural numbers:

```haskell
Parity : Nat -> Nat -> Prop
Parity = R.on Nat.even

ParitySetoid : S.Setoid Nat
ParitySetoid = S.make Parity (R.onEquivalence Nat.even)
```

Two naturals are related when their `even` observations are equal. The
relation remains constructive and its reflexivity, symmetry and transitivity
come from the existing `Relation` library.

## Respectful functions

[Respectful.nk](../tests/setoids/Respectful.nk) defines the key setoid
abstraction directly:

```haskell
Respectful : (a -> a -> Prop) -> (b -> b -> Prop) -> (a -> b) -> Prop
Respectful = r => s => f =>
  (x : a) -> (y : a) -> r x y -> s (f x) (f y)
```

It also provides:

- `Respectful2` for binary operations;
- `Pointwise` equivalence of two functions;
- identity and composition of respectful functions;
- one argument at a time for binary respectful operations.

[Map.nk](../tests/setoids/Map.nk) packages a function with its respectful
proof as a `Sigma`. This is a dependent package at the boundary, while the
proofs themselves use ordinary named functions and relations. The concrete
client composes parity observation with Boolean negation and proves the
composed map pointwise equal to the direct function.

## What is reusable

The construction gives the useful setoid layer without pretending to be a
quotient:

- a relation can forget representation details through an observation;
- functions carry explicit respectfulness proofs;
- binary operations state congruence in both arguments;
- map composition preserves respectfulness;
- a caller can inspect the equivalence laws;
- no canonical representative or quotient elimination is introduced.

This is enough for early algebra and constructive collection APIs. A theorem
that needs equality of functions or a quotient's universal property still
has to state and prove that stronger property separately.

## Negative controls

[setoids.py](../tests/setoids.py) checks all positive modules in default and
reduced replay. It also rejects:

- `Nat.isZero` as a map from the parity setoid to the Boolean equality
  setoid, because zero testing does not respect parity;
- the Boolean `not` respectfulness proof when a natural parity domain is
  required.

The error messages identify the operation or proof with the mismatched
relation. The M4 algebra harness continues to run alongside these checks.

## Reproduce

```sh
nix develop .#formal -c python3 tests/setoids.py
nix develop .#formal -c python3 tests/algebra.py
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
```
