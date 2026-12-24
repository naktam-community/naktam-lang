# M17: Total computation from a constructive zero decision

M17 adds a total computational reciprocal and division adapter over the
existing rational setoid. It uses M13's indexed `ZeroDecision` as input data:
zero maps to zero, and a nonzero decision carries the exact `Nonzero` witness
needed by M13's inverse. No compiler, kernel, primitive, axiom, or trusted
interface changed.

## API

`inverseFrom` and `divisionFrom` accept an explicit `ZeroDecision`. Their
total wrappers use `decideNonzero`. The inverse law and right division law
remain indexed by `Nonzero`, matching the witness that the computation uses.
This retains a constructive computational interface without turning a
proposition into data.

## Apartness boundary

At M17 (`a773c63`), the proof by cases on `ZeroDecision x` failed replay
in both modes. Its zero branch used `L.absurd (apart eq)` to prove a
proposition about the computed value. The nonzero branch used M13's
`inverseLaw` with the witness supplied by the decision. Neither branch
attempted to extract a computational witness from apartness.

[M18](MATHLIB-M18.md) isolated the failure to the inferred proposition in
`L.absurd`, not the dependent match. The former rejection is now a positive
regression; the M17 negative control rejects the inverse law at zero.

## Verification scope

The [harness](../tests/m17.py) checks the library, client and negative
control in default and reduced modes, then evaluates the client.
