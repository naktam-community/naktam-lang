# M21 relation-indexed total field package

M21 combines the rational setoid, commutative ring, total reciprocal, and
multiplicative apartness results in a reusable field-law record. The generic
record keeps the relation and each operation explicit. The inverse is total,
with its value at zero recorded as equivalent to zero. This makes total
division well behaved across all representatives, including zero.

## Reciprocal respects equivalent fractions

`tests/m21/Reciprocal.nk` proves `nonzeroApart` from inverse multiplication
and one-apart-zero. `inverseFromRespect` then considers both constructive
zero decisions. If both inputs are zero, both reciprocals compute to zero. If
only one input is zero, equality of the inputs contradicts nonzero apartness.
For two nonzero inputs, M13's inverse uniqueness proof establishes equivalent
reciprocals. All case analysis is over decision data, and contradictions are
used only to prove propositions.

The resulting `inverseRespect` theorem applies to all rational inputs,
including different fraction encodings of zero. The proof does not infer a
raw equality of reciprocal representatives.

## Generic package and consequences

The record in `tests/m21/Field.nk` combines the following components.

- A setoid equivalence relation.
- A commutative ring over that relation.
- A respectful total inverse and its zero law.
- M19's multiplicative laws for apartness defined as the complement of equality.

Its generic theorems derive reciprocal and division respectfulness, recover
the numerator when dividing by a value apart from zero, characterize division
by zero, and cancel a nonzero factor. The rational instance is in
`tests/m21/Rational.nk`. The generic record uses complement apartness in its
multiplicative laws. It does not assert cotransitivity for arbitrary setoids.
The rational cotransitivity proof remains available through M16.

The client checks equivalent positive and negative fraction representations,
zero fractions with different encodings, division by zero, nonzero division
recovery, and cancellation. Evaluation returns

```text
[True, True, True, True, True, True, True, True, False]
```

The last value confirms equivalent reciprocals need not have raw-equal
denominators. Negative controls reject raw reciprocal reflexivity, a field
record indexed by a different inverse, and recovery of the numerator when
dividing by zero.

## Replay limitations

`ProjectionReplay.nk` records a core replay failure when directly projecting
the dependent `inverseRespect` field from the concrete rational package. The
diagnostic compares expanded record types. M21 preserves the reproducer
without claiming a complete diagnosis. A generic accessor avoids this failure.

`EndpointReplay.nk` separately reproduces a reduction-limit diagnostic when
specializing a broad `Respectful` alias at two concrete zero fractions. The
rational module exposes named wrappers whose signatures keep `Q.Same` and
the reciprocal or division endpoints explicit. Default and reduced replay
both check these wrappers and all positive rational clients. No checker limit
was changed to accommodate these proof shapes.

## Verification

The harness in `tests/m21.py` checks all positive and negative fixtures in
default and reduced replay. The M21 harness is part of `tests/integration.sh`.
No compiler, grammar, kernel, trusted rule, or external Mathlib source was
changed.

The separate external-corpus run passed all 13 modules and every expected
research probe result. It took 95.611 seconds with peak child RSS of
291,692 KiB while the workspace verification was also running. This is one
compatibility measurement without a before-and-after performance comparison.

Full `nix develop .#formal -c make verify` passed, including the workspace
Rust suite, integration replay, construction interchange, kernel boundary
checks, the Lean audit and regressions, and agreement on all 8,109 Rust/Lean
cross-check cases.
