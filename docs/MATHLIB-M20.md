# M20 field-law compatibility boundary

M20 checks the rational operations against the unchanged external
`FieldTheory.FieldInvLaws` interface. The operations fit `FieldOps`, and
four apartness fields have checked rational proofs. The remaining field,
`invMul`, requires a raw equality contradicted by a concrete fraction.
The rational setoid inverse law remains valid.

## Checked comparison

The [setoid fixture](../tests/m20/SetoidFieldInv.nk) packages M19's laws
and M18's inverse theorem at their existing relation.

```text
M.Laws Q.Same Q.mul one zero totalInverse
```

The [boundary fixture](../tests/m20/Boundary.nk) constructs the actual
external `FieldOps Q.Rat` record with the existing rational operations.
It also packages the four compatible fields, `oneApartZero`, `mulApart`,
`apartMulLeft`, and `apartMulRight`. These fields express apartness and
have the same rational proofs as M19.

The external `invMul` field requires the following proposition.

```text
Q.mul x (totalInverse x) === one
```

The corresponding M18 theorem proves the following relation.

```text
Q.Same (Q.mul x (totalInverse x)) one
```

For `half = 1/2`, the product computes to `2/2`. The setoid relation
identifies this value with `one`. Raw equality would imply equality of
their denominators, `2 === 1`. Projecting denominators, subtracting one,
and applying `succNotZero` proves the contradiction. The checked theorem
`noRawInstance` uses this argument to refute every inhabitant of the
external `FieldInvLaws` type for these exact operations and apartness.

The [rejected record](../tests/m20/RawFieldInv.nk) independently checks
that substituting M18's theorem for the external `invMul` field produces
a type mismatch. Its harness verifies that the error points to that field.

## Scope

`FieldOps` carries operations without field-law obligations. It is valid
to construct this record for rationals. The full ordinary-equality law
package for those operations is refuted by `noRawInstance`.

An external interface parameterized by an equivalence relation could
express the existing rational laws. A canonical carrier or quotient-based
construction would be a separate design requiring its own operations and
proofs. M20 keeps the external corpus unchanged and retains M19's checked
setoid API. No compiler, kernel, primitive, axiom, or trusted interface
changed.

## Checks

The [harness](../tests/m20.py) replays both positive modules and the
rejected external record in default and reduced modes. It evaluates the
boundary client to `[True, False]`, confirming setoid equality of the
product and `one` alongside unequal raw denominators.

Full `nix develop .#formal -c make verify` passed, including integration,
construction interchange, kernel tests, the Lean audit and regressions,
and the 8,109-case Rust/Lean cross-check. The independent external-corpus
run passed all 13 modules and all expected research probe results.
It took 97.432 seconds with peak child RSS of 291,568 KiB during the
workspace verification run. This records the compatibility workload;
it is a single run without a before/after performance comparison.
