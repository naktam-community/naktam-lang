# M16: Constructive rational apartness

M16 adds a rational apartness relation compatible with the external
constructive order/apartness vocabulary. It uses the existing relation
`Q.Same` and decision procedure; no compiler, kernel, primitive, axiom, or
trusted interface changed.

## Relation

The checked library defines

```text
Apart x y = Not (Q.Same x y)
```

and proves the standard apartness laws: irreflexivity, symmetry, and
cotransitivity. Since rational equality is decidable, it also provides a
constructive decision procedure for `Apart`.

The client checks three important cases:

- `1/2` and `2/4` are equal as rationals, so their apartness decision is
  negative;
- `1/2` and `1/3` are apart, so their apartness decision is positive;
- the original rational setoid decision remains positive for equality of
  `1/2` and `2/4`.

Evaluation returns:

```text
[True, False, True]
```

A negative control rejects `Refl` as evidence that the equivalent
representatives `1/2` and `2/4` are apart.

## Boundary with nonzero data

M13's `Nonzero x` is computational data containing a positive or negative
numerator magnitude. M16's apartness is a proposition, `Not (Q.Same x zero)`.
The compiler correctly does not allow a matching lambda to eliminate an
apartness proposition into a `Nonzero` value. This is intentional: deriving
computational magnitude data from a proposition would require a constructive
choice principle or a separate data-producing decision interface.

Therefore the two interfaces remain explicit and complementary:

- use `Apart` for positive propositional distinction and external apartness
  laws;
- use `Nonzero` or `ZeroDecision` when a reciprocal must compute a rational
  result.

The M16 harness checks the library and client in both replay modes, evaluates
the result, and checks the invalid evidence control. The unchanged external
corpus still passes all 13 modules.
