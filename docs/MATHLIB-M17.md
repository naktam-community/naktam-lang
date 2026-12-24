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

M16 defines rational apartness as `Not (Q.Same x zero)`. It is not currently
possible to derive M13's computational `Nonzero x` payload from that
proposition through an indexed `ZeroDecision` match in a theorem whose result
depends on the matched decision. A minimal reproducer using only the zero
branch contradiction and a reflexive positive branch reaches core replay and
fails with differently reduced rational equality endpoints. Factoring the
contradiction out does not change that result. The same issue appears when
packing the reciprocal and conditional law in a dependent `Sigma`.

The direct data-indexed API is checked: `inverseLawFromNonzero` and
`divisionRightFromNonzero` use M13's existing proofs at the same witness
index. M17 therefore does not claim an apartness-conditioned inverse law.
Resolving that limitation requires a focused dependent replay investigation;
M17 does not weaken Prop-to-data elimination or alter trusted behavior to
work around it.

## Verification scope

The new module is intended to replay against the unchanged M10, M13, and M16
libraries in both default and reduced modes. The external Mathlib corpus and
all earlier milestone behavior remain outside this change.
