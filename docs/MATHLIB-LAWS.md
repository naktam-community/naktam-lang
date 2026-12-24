# M5: reusing mathematical properties

M5 keeps mathematical laws as ordinary predicates and records. A theorem
can consume the smallest property it needs, while a client can compose those
properties into a local package when several results use them together.
There is no structure inheritance, coercion or new typeclass mechanism.

## One theorem, several operations

[Reuse.nk](../tests/algebra/Reuse.nk) defines one `right` theorem:

```haskell
right : @{a : Type} -> (m : A.Monoid a) -> A.Commutative m.combine
      -> A.LeftIdentity m.combine m.empty -> A.RightIdentity m.combine m.empty
right = m => comm => left => A.rightFromLeft m.combine m.empty comm left
```

The same theorem derives right identity for natural addition and natural
multiplication. List append uses its own direct proof because it is not
commutative. This keeps the premise honest: the reusable theorem does not
pretend that all monoids have a right identity derived from a left identity.

## Composing only related properties

[Composition.nk](../tests/algebra/Composition.nk) groups two properties into
`Split m` and adds a right identity to make `Laws m`. This is an ordinary
record of already checked propositions. `commutative` constructs it from a
left identity, associativity and commutativity. [LawsClients.nk](../tests/algebra/LawsClients.nk)
constructs the package for both natural addition and multiplication and
projects the reusable right identity.

The grouping is local and purpose driven:

```haskell
Split = m => {
  left : A.LeftIdentity m.combine m.empty,
  assoc : A.Associative m.combine
}

Laws = m => {
  split : Split m,
  right : A.RightIdentity m.combine m.empty
}
```

A theorem that only needs `Split m` does not require a full `Laws m`. This
is the same principle as selecting operations explicitly and inferring only
law dictionaries in M4.

## Negative controls

The harness checks default and reduced replay and expects these failures:

- Supplying multiplication's left identity to the addition package reports
  the expected `0 + x = x` versus `1 * x = x` mismatch.
- Supplying multiplication commutativity to the addition theorem reports the
  operation mismatch after reduction.
- List append is not accepted as an instance of the commutative theorem.

These failures show that reuse follows the indexed operation argument. A
proof of `Commutative A.product.combine` cannot satisfy
`Commutative A.sum.combine` merely because both operations have type
`Nat -> Nat -> Nat`.

## What this says about inheritance

For this scale of algebra, named properties and small composition records
provide the useful part of an inheritance hierarchy:

- a theorem states its exact assumptions;
- a stronger package can be assembled at a client boundary;
- individual properties can be reused by unrelated operations;
- a wrong operation remains a type error;
- no parent projections or coercions are needed.

This does not prove that larger developments never need better notation or
library tooling. It does show that structure inheritance is not currently a
foundational requirement for the constructive algebra already present in
Naktam.

## Reproduce

```sh
nix develop .#formal -c python3 tests/algebra.py
nix develop .#formal -c python3 tests/algebra.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
```
