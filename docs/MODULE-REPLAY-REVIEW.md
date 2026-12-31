# Formal review before P11 kernel implementation — 2026-12-31

Reviewed the [design](MODULE-REPLAY.md), [P7 split](REPLAY-SESSIONS.md),
[trust boundary](../crates/verify/TRUST.md#reduced-replay),
[rule inventory](../crates/kernel/AUDIT.md), and Rust replay, declaration,
data, normalization, representation and export paths. Prefix equality alone
cannot justify a non-prefix hit; a module name, source identity, candidate
probe or previously erased result is not evidence for such a hit either.

**Checked before implementation.** `nix develop --offline .#formal -c make
formal` passed, including 1,699 audited definitions/theorems, regression
suite and `#print axioms` for both new lemmas (no axioms).
[Observations.rejoin and versions](../formal/Naktam/Observations.lean)
model a deterministic judgment as an adaptive query tree. Induction on the
old computation proves that matching the old observations, **including
None**, suffices for the same outcome, even with different unobserved keys.
The second lemma factors this through key-specific values of writer tokens.
This does not verify Rust instrumentation, fuel, or the trusted seed.

**Refinement argument and review obligations.** Induct over *current*
headers after ordinary declarations, highest-ID scan and reserve. The same
seed has the same answer for each name without a writer. Each new token is
unique while reachable. For an old token to recur, require the same ordered
module prefix, exact pre-erasure inputs, equal incoming writer tokens and
cold local state, and the exact old fresh counter. Treat the counter,
primitive rules, input shape, fixed maps and complete proposals as parameters
of the query, not observations. The token of a name denotes all its maps
together, including absent fields. Include prior versions of **all possible
writes** in the observations so untouched components also agree. Then the
lemma gives identical effects; replay installs those effects into today's
state, not a snapshot of unrelated bindings. Data effects are recomputed
and can keep a token only under the same conditions and cursor result. A
mismatch gets a distinct token; followers cannot join using stale answers.

* Instrument `global_type`, `lookup_body`, `lookup_constructor`,
  `lookup_recursor` before lookup, plus inert-head definition and family
  membership. Observe the header's own name (absence and prior signature),
  constructors and every `Elimination::ALL` name including absent private
  cases. This also covers data's direct map accesses and its internal reads
  after writes: equal parameters and prior bindings give the same sequence
  of temporary effects. Review raw map access inventories, including
  signatures. Recording must be private, synchronous and scoped even on
  unwinding. A failed header cannot publish. No proof via test-only probes.
* Nothing reads order during ordinary checking. Reappend in current order.
  No moving generated terms or binder renaming in replay. No reuse after
  `main`, warm text lists or residual scopes. Preserve preflight and export
  on every call. The entry application and mixed input slots are not in the
  reusable judgment. No public API or frozen rule change is needed.
* Adversarial checks: unrelated insert/delete/reorder, transitive change,
  new earlier writer or missing global, overwritten signature, family and
  generated names, exact counter drift, bad evidence after a hit, failed
  publication, full versus session replay including diagnostics and order.
