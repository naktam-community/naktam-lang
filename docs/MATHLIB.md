# Constructive mathematics research

Use constructive mathematics to improve dependent programming in Naktam,
not to introduce a second language. Keep the grammar, compiler name, file
format and construction semantics. Start with ordinary functions and
checked library data, then improve elaboration. A useful elaborator may
suggest terms, but only independent replay can accept them. No implicit
choice, excluded middle or extensionality axioms.

Work on `research/mathlib` from `08b3471`. Keep each change independently
reviewable. Do not edit the sibling Mathlib as a way of making a regression
pass. See the [baseline](MATHLIB-BASELINE.md) and the existing
[kernel roadmap](ROADMAP.md).

## Completed checkpoints

- **M0: Baseline.** Reproduce the 13 probe groups, run the existing language
  suite and measure all 13 external modules. Separate confirmed defects
  from restrictions and reports needing smaller examples.
- **M1: Elimination.** Lower applied and locally bound matching lambdas
  returning proofs using existing checked eliminators. Test nested matches,
  captures, data results and invalid cases. Neither proof wrappers nor a
  weaker replay path are acceptable fixes.
- **M2: Predicate inference.** Infer omitted unary predicates under paired
  binders, including transparent existential encodings. Keep explicit
  applications, scope checks and independent replay. Compare equivalent
  local, imported, aliased and projected expressions. See the
  [inference limits](language.md#inferring-a-predicate-under-a-binder).
- **M3: Diagnostics.** Preserve available aliases, locate differing fields
  and explain unresolved constraints and rejected dictionaries. Bound
  default diagnostics, with [full CLI detail](usage.md#read-a-checker-error)
  on request. See the [stress measurements](MATHLIB-BASELINE.md#m3-comparison).
- **M4: Algebra without new semantics.** [Compare five ways to write the
  same group proofs](MATHLIB-ALGEBRA.md). Prefer explicit operations and
  scoped laws for these theorems. Keep rows independent and reserve `Sigma`
  for transporting a value with its laws. No dependent record extension.
- **M5: Reusable laws.** [Compose properties explicitly](MATHLIB-LAWS.md)
  across operations and compare signatures, dictionary ambiguity and
  checking costs without special inheritance.
- **M6: Setoids without quotient semantics.** [Define equivalence relations
  and respectful maps](MATHLIB-SETOIDS.md) with existing `Sigma` and `Prop`
  abstractions. Start with a parity client; M10 reuses these abstractions
  for integers and rationals.
- **M7: Topology and parameterized categories.** [Separate pointwise proofs
  from stronger equality](MATHLIB-M7.md). Characterize identity continuity
  and the identity laws for indexed function spaces with local premises.
- **M8: Elaboration.** [Construct pairs through aliases and preserve record
  proof layouts](MATHLIB-M8.md). Keep binder identities distinct when
  embedding reduced field types in constructors and projections.
- **M9: Library layout and tooling.** [Check external source dependencies
  and nested modules](MATHLIB-M9.md) with shared CLI and editor resolution.
  Preserve sibling imports, bundled `Std/`, declaration identity, cycle
  detection, dictionary visibility and independent replay.
- **M10: Constructive numbers.** [Build integers and positive-denominator
  fractions](MATHLIB-M10.md) as setoids. Decide their relations and prove
  that negation, addition and multiplication respect them without primitive
  quotients or canonical representatives.
- **M11: Setoid algebra.** [Prove commutative ring laws](MATHLIB-M11.md)
  for both M10 constructions. Reuse cancellation, inverse uniqueness,
  involution, right distributivity and multiplication by zero across them.
- **M12: Bounded replay.** [Check the six equivalent M11 forms](MATHLIB-M12.md)
  without spending unfolding fuel on suspended lambdas or failed branch
  selection. Keep the existing limits, equations and independent replay.
- **M13: Constructive field operations.** [Add reciprocal and division](MATHLIB-M13.md)
  to the rational setoid using indexed nonzero data, a generic inverse
  uniqueness argument and explicit respectfulness proofs. Do not eliminate a
  proposition-level nonzero refutation into a computational rational.
- **M14: Division laws.** [Harden the rational field interface](MATHLIB-M14.md)
  with denominator cancellation and representation-independent division over
  equivalent fraction representatives, while keeping nonzero witnesses tied
  to their exact rational indices.
- **M15: Equality boundary.** [Compare the rational setoid with the
  external field interface](MATHLIB-M15.md). Confirm that equivalent raw
  fraction representatives are not definitionally equal, so constructive
  field laws must stay phrased through the rational setoid.
- **M16: Rational apartness.** [Add a positive apartness relation](MATHLIB-M16.md)
  for rationals using the existing equality decision. Keep apartness and
  computational nonzero witnesses distinct rather than eliminating Prop into
  data.
- **M17: Total rational computation.** [Add total inverse and division
  adapters](MATHLIB-M17.md) driven by M13's indexed zero decision. Keep laws
  indexed by computational nonzero witnesses and reproduce a replay failure
  in the apartness-conditioned proof.
- **M18: Inferred goals and rational laws.** [Preserve the original goal for
  bare result parameters](MATHLIB-M18.md). Prove the inverse and division
  laws for M17's total operations under M16 apartness, without changing replay.
- **M19: Multiplicative apartness.** [Derive constructive field apartness
  laws](MATHLIB-M19.md) from the existing setoid cancellation and inverse
  packages. Keep double reciprocal equality phrased through `Q.Same`.
- **M20: External field compatibility.** [Check the boundary with the
  ordinary-equality field record](MATHLIB-M20.md). Package the operations
  and compatible apartness fields, and refute the full raw-equality laws
  by projecting denominators at `1/2`.
- **M21 relation-indexed total field package.** [Package setoid field laws
  and total rational division](MATHLIB-M21.md). Prove reciprocal respectfulness
  across equivalent fractions, including zero representatives, and derive
  division respectfulness, division by zero, cancellation, and nonzero
  division recovery from the packaged laws.

See the [M1](MATHLIB-BASELINE.md#m1-comparison) and
[M2](MATHLIB-BASELINE.md#m2-comparison) results. A client of the actual
`GroupTheory.nk` proved `G.inverse g x === (fst g).inv x` by `Refl` even on
the baseline; obtain a different reproducer before changing imported
unfolding behavior.

## Measurement policy

Keep M5–M7 and M10–M11 library-only. Compare simplified fixtures separately
from the unchanged corpus. Measure hidden applications, positional projections,
wrapper usage, diagnostic size, check time and peak RSS. Investigate
repeatable slowdowns above 10% with comparable builds and machine load.

## Trust boundary and release gates

Keep these experiments free of new trusted rules, primitives and signatures. Review
function eta, proof irrelevance and universe formation **separately**;
none follows from the `Dec` example. Evaluate computational well-founded
recursion, funext, quotients and proof-producing automation only against
concrete limitations of existing alternatives.

For any foundational proposal, specify the rule, counterexamples to
simpler alternatives, conversion, substitution, elimination and erasure
behavior. Review the [frozen interface](../crates/verify/TRUST.md#frozen-interface-kernel-xxxii)
and [rule audit](../crates/kernel/AUDIT.md). Require independent formal
model changes, affected proofs, Rust acceptance and rejection tests,
cross-checks and explicit review before integration. The Lean reference
checker is not a soundness proof for the entire Rust implementation.

Run `make test`, `make kernel-boundary` and the [probes](MATHLIB-BASELINE.md)
at each checkpoint; run `nix develop .#formal -c make verify` for the full suite. Before
upstream integration also exercise native independence, compiler equivalence
and dynamic builds on their provisioned runners. Keep negative tests for
invalid evidence, ill-typed terms, malformed submissions and universe leaks.
