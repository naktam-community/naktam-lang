# Formal review before changing check export — 2026-12-31

Reviewed [the design](CHECK-EXPORT.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), `Kernel::recheck_with`, `ReplaySession`,
`Term::export`/`export_body`, `Environment`'s `Normalize` implementation,
computation, representation, arithmetic templates and elimination. Before
changing trusted Rust, `nix develop --offline .#formal -c make formal` passed
including the 1,880-declaration audit (only `propext` and `Quot.sound`
permitted). [CheckExport](../formal/Naktam/CheckExport.lean) proves success
iff clean on abstract trees, preservation under selection, rebuilding and
substitution, and the sufficient test with exact fallback. The result does
not assume that normalization reflects cleanliness. It is not a proof about
Rust's reducer, its fuel, or the completeness of the following inventory.

* `into_code` rejects only draft nodes. Flattening immediate applications
  still visits their arguments and bodies. Saturated transport drops a known
  constant head, checks **all** operands and retains the payload. Annotations,
  product domains, lists and unused binders are not exceptions. Usage bits,
  constructor masks, integer IDs, keys and layouts have no `Result` failure.
* Only ordered global types are normalized by export. Include all globals,
  definitions (including adapters and bootstrap), entry and its result type,
  and cached lists in the scan. Guard order membership, empty lets and the
  normal identity range. No maps from a submission supply the answer.
  `Environment` has no solutions, pattern or law hook. `nf` can stop with
  syntax, substitute or freshen locals, select a handler/argument/body,
  recombine ordinary nodes or compute literals. Recursor layouts contain
  no terms. `Steps::compile` restricts RHS syntax to known globals, locals,
  naturals and applications. Compact list and integer steps add no draft
  syntax. Computed cache entries are literal text lists only. Thus each
  result has the modeled `From` property, including at a fuel cutoff.
* The additional `nf` calls during export change only a discarded environment.
  The admission log ends before export and contains no such fresh IDs or
  cache entries. No public continuation may choose success; publish both
  histories only after the selected kernel finisher succeeds. Bootstrapping
  and executable consumers keep their existing paths. Session keys, validation
  of representation inputs, entry synthesis and the trial are unchanged.
* Future new fallible export rules or reduction sources require revisiting
  this sufficient condition. Any dirty scan must run the full implementation,
  not guess its result. Compare failures as well as successful checked outputs.
