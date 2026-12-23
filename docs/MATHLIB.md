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

## First checkpoint

- **M0: Baseline.** Reproduce the 13 probe groups, run the existing language
  suite and measure all 13 external modules. Separate confirmed defects
  from restrictions and reports needing smaller examples.
- **M1: Elimination.** Lower applied and locally bound matching lambdas
  returning proofs using existing checked eliminators. Test nested matches,
  captures, data results and invalid cases. Neither proof wrappers nor a
  weaker replay path are acceptable fixes.

M0 and M1 results are recorded in the [comparison](MATHLIB-BASELINE.md#m1-comparison).
For M2 start with R07-intro and R07-elim, not transparency syntax. In both
cases unification leaves an unsolved predicate applied to a bound variable.
Test inferring that predicate only where the arguments uniquely determine
it, alongside ambiguous and scope-escaping counterexamples. A client of
the actual `GroupTheory.nk` proved `G.inverse g x === (fst g).inv x` by
`Refl` on both builds; obtain a different reproducer before changing
imported unfolding behavior.

## Later checkpoints (not part of M1)

| Stage | Experiment and acceptance condition |
|---|---|
| M2 | Compare equivalent refactorings across aliases, projections, imports and explicit/implicit applications. First reduce failing real examples; fix inference without defaulting ambiguous arguments. Document conversion limits. |
| M3 | Preserve aliases and show the first differing subterm, unresolved constraints and dictionary candidates. Share CLI/LSP diagnostics; target 8 KiB per default error and opt-in detail. |
| M4 | Prototype small named dependent products as checked `Sigma` telescopes. Preserve canonical independent rows. Earlier labels scope over later types; check literals in dependency order. Reject forward references, cycles and row updates on dependent layouts. Require projections through aliases and imports before adoption. Stop for review if representation cannot preserve names safely. |
| M5 | Build setoids, respectful maps, pointwise equivalence, congruence and verified laws on existing `Std` abstractions. Test representative integer and rational constructions without primitive quotients. |
| M6 | Exercise dictionary inheritance, multiple operations, ambiguity and cycle bounds. Keep scoped selection and explicit alternatives; no new instance syntax. |
| M7 | Add explicit project roots and hierarchical paths, preserving sibling and `Std/` imports. Check canonical identities, cycles, CLI/LSP agreement and cache invalidation without bypassing replay. |

Try M4 on a group, topology, homomorphism, parameterized category and a
length-indexed buffer. Compare simplified fixtures separately from the
unchanged corpus. Measure hidden applications, positional projections,
wrapper usage, diagnostic size, check time and peak RSS. Investigate
repeatable slowdowns above 10% with comparable builds and machine load.

## Trust boundary and release gates

Keep M0–M6 free of new trusted rules, primitives and signatures. Review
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

Run `make test`, `make kernel-boundary` and the probes at each checkpoint;
run `nix develop .#formal -c make verify` for the full suite. Before
upstream integration also exercise native independence, compiler equivalence
and dynamic builds on their provisioned runners. Keep negative tests for
invalid evidence, ill-typed terms, malformed submissions and universe leaks.
