# Replay rule audit (Kernel XXX)

Read this alongside the [trust inventory](../verify/TRUST.md) and
[Lean coverage](../../formal/README.md). Scope: what can make a **production
submission** pass, including admission of the bundled prefix. The Rust
implementation is trusted, not verified by Lean. A reference result below
applies only to the explicitly modeled fragment. Regression names are in the
[mutation suite](../verify/src/kernel/tests.rs) unless linked otherwise.

## Admission and authority

For the design, threat model, exact equality conditions and formal split
theorems, see [Ordered replay sessions](../../docs/REPLAY-SESSIONS.md), the
[module design](../../docs/MODULE-REPLAY.md) and [formal review](../../docs/MODULE-REPLAY-REVIEW.md).

| Source and decision | Required invariant | Regression / outstanding trust |
| --- | --- | --- |
| `ReplaySession::run` (`recheck` or `validate`), `Trial::record`, `Trial::restore` | An immutable pre-erasure admission is produced only by this kernel with its fixed seed after complete success. Visit all headers after preflight, restore only matching ordered module prefixes at the same private allocation offset with matching earlier writer identities, regenerate data, and stop on warmed cache or entry. Never accept a disk record as a judgment. | `session_matches_fresh_replay_and_never_uses_erased_proof_identity`, `changing_a_dependency_invalidates_the_unchanged_suffix`, `replay_log_rechecks_families_entry_and_changed_constructor_sets`. `Batch.resume` proves the split for the logical model, not Rust state matching. |
| `Trial::begin`, `matching`, `State::id` | Both runs must reserve above fixed seed and submission IDs. Only qualified imports may rejoin across a base change, with identical submitted IDs and matching relative endpoints within the lower half. Never wrap allocation. Generated adapters use current IDs. | [Supply review](../../docs/BINDER-REPLAY-REVIEW.md), Lean `FreshSupply.resume`, `advance`; `shifted_reservation_does_not_rename_submitted_ids_or_skip_proof_checks`, `shifted_replay_falls_back_at_seed_and_cursor_bounds`, `matching_absolute_cursor_is_not_a_match_at_different_offsets`. |
| `session::observe`, `writes`, `Trial::matching`, `append` | Record all name reads, even misses, at type/body/layout lookups and direct inert-head membership checks. Include the old versions of all possible writes, including signatures, constructors and generated names. Advance writer identity only from the current independent run or an unchanged prior admission. A module key alone never authorizes reuse. | `module_rejoin_checks_transitive_writers_even_after_an_unrelated_hit`, `recording_observes_missing_bindings_and_discards_interrupted_scopes`, `definition_access` raw-map inventory. Lean `Observations.versions` models deterministic adaptive reads, not the Rust instrumentation. |
| [Verifier](../verify/src/lib.rs) `prelude`, `run_with`; [kernel](src/lib.rs) `new` | Seed `Prop : Type`, `Type : #Kind` and previously admitted declarations. Copy types and computational state, never the final elaborator, its locals, solutions, entry, signatures or reduction caches. | [Snapshot test](src/tests.rs), `no_forward_definitions_or_elaborator_solutions`. Seed assembly and freshness are trusted. The low-level crate accepts caller-selected seeds; it cannot manufacture `Verified`. |
| `host`, `interface_sort`, [registry](src/interface.rs) | New, closed, well-sorted interface, not a direct proof. Classify all 26 names, validate twenty-one execution tags and derive saturation masks. Only bootstrap can submit a batch. | [Bootstrap tests](../verify/src/audit.rs), `Host.operand_count`. This is not a consistency check: the actual **types**, not merely names and slots, are assumptions. |
| `recheck_sealed`, [sealing and indexing](../verify/src/lib.rs) | Replay the bodies transparently first. Require signatures, reject data, and form the exact signatures again with earlier batch bodies hidden. Export only propositions' proofs or predicates ending in `Prop`, atomically. | `sealed_signatures_cannot_be_detached_from_their_replayed_proofs` in the [audit tests](../verify/src/audit.rs). Lean [Batch](../../formal/Naktam/Batch.lean) covers ordered logical declarations, not Rust name resolution or publication. Templates are elaboration inputs only. |
| [Arithmetic bootstrap](../verify/src/arithmetic.rs), [list bootstrap](../verify/src/contracts.rs) | Laws must be sealed before private renaming; `Law::read` admits only closed single-variable Nat equations with fixed atoms. Their witnesses must type-check again. Computational contracts instead require definitional equality with the optimization disabled. | `dependent_laws_do_not_authorize_reflexivity_in_replay`; contract tests cover corrupt equations and circular rewrites. Equation selection, arity and enabling order remain trusted. |
| `declarations`, `highest`, `reserve`, [term walk](../core/src/term.rs) | No duplicate keys, orphan stores, missing or repeated declarations, reserved names, free/zero locals, repeated live IDs, metas or malformed spines. Reserve above every submitted ID. Scope is not a typing judgment: residual cases and evidence slots also fail typing or export. | `replay_checks_scope_before_opening_binders`, `replay_rejects_duplicate_inputs_and_orphan_entries`. Canonical encoding is tested against Lean, not proved to implement the Rust walk. |
| `validate`, `validate_export`, `export` | Identical replay before either private finisher. Only skip materialization if **all** sources are free of draft nodes and computation preserves that property; otherwise full export decides. No new seed authority, public callback, weakened entry check or checkpoint publication on failure. | `validation_falls_back_to_the_exact_export_decision`, `failed_validation_does_not_publish_admissions`, `validation_and_execution_share_only_successful_checkpoints`. Lean `CheckExport.validate` assumes the [reviewed structural closure](../../docs/CHECK-EXPORT-REVIEW.md); revisit on any new failure, source of syntax or reduction hook. |
| `replay`, `declaration`, `recheck_library`, `recheck` | A signature alone never supplies a global. Check each type and body against the preceding environment before installation. No self-reference. Use only replayed order and layouts. Candidate probes cannot publish anything. | `checks_signatures_ascriptions_and_unused_lets`, `residual_matches_and_recursion_are_rejected_even_in_signed_definitions`, `only_bootstrap_can_supply_payload_layouts`. Unconsumed proposal maps are not executable definitions. |
| `entry`, `inputs`, [input kinds](../core/src/objects.rs) | Check exactly one explicit argument: the derivation map `#inputs` or a [mixed product](#mixed-input-entry). Check hidden arguments outside the slot scope and substitute through the result. | `entry_uses_the_actual_input_set_and_package_evidence`, `replay_rejects_forged_store_handles_and_changed_input_kinds`, `mixed_entry_checks_slot_identity_and_confines_handles_to_the_argument`. Host fulfillment and concrete identity remain external. |

## Logical rules in [lib.rs](src/lib.rs)

| Decision | Required invariant | Regression / model |
| --- | --- | --- |
| `form`, `classifier`, `infer(Pi)` | Form only at `Prop`, `Type` or internal `#Kind`. The classifier is not first class. Evidence domains are propositions. Large domains raise non-propositional products. Products bind only in their ranges. | `exhausted_unfolding_cannot_resize_a_product_field`, `a_forged_role_or_certificate_cannot_erase_a_data_argument`; Lean `small_product`, `type_not_small`. |
| `bind`, `infer(Local/Const/Ann)`, `check(Lam)` | Resolve only active locals or admitted globals. Check annotations before discarding them. Open function body and range at one fresh variable and restore scope on failure. | `local_definitions_cannot_rewrite_the_expected_types_binders`, `replay_locals_and_let_values_are_scoped_even_on_failure`; Lean `check_sound` on closed logical terms. |
| `infer(App)`, `application`, `let_body` | Check each argument before dependent substitution. An immediate lambda checks even a discarded argument; its fresh definition is scoped. A checked let frame retains no redundant RHS restoration copy; inference preserves originals for dependent result types. Only grouped `#list.blocks` tails that reduce to literal text lists are eagerly memoized; runtime lists stay suspended. | `checks_inserted_arguments_before_computing_the_result`, `shared_manifest_tails_are_checked_before_use`, [runtime lists](src/tests.rs); Lean `HasType.sub`. Rust let-bound conversion is stronger than ordinary lambda typing. |
| `primitive(=)`, `check(#proof)` | Check endpoints at one classifier; require conversion, not an erased slot or proposition search. | `equality_replay_never_reorients_or_reorders_submitted_proofs`. The Rust internal `#Kind` carrier is outside Lean's equality fragment. |
| `primitive(#subst)`, `substitution` | Check both endpoints, result sort, motive, directed witness and payload. Computational transport permits a small carrier or `Type`; proof transport accepts a well-formed carrier. No special typing rule for derived equality helpers. | `transport_checks_the_witness_and_payload_even_when_the_result_is_constant`, `large_carrier_substitutions_follow_the_supplied_direction`. Lean checks dependent transport; it does not prove Rust erasure. |
| `infer(Nat/Text/List)`, `check(List)` | Literal carriers come from the fixed prefix. Empty lists need a contextual element type. Inferred lists require an element type at `Type`; check all elements. | `specializes_hidden_products_and_literal_domains_before_checking_arguments`, `literal_bridge_rejects_an_incompatible_checked_family`. Rust literal typing is trusted. |

## Data and conversion

| Source and decision | Required invariant | Regression / model |
| --- | --- | --- |
| [Data](src/data.rs) `declare`, `data`, `instance` | Form family and constructors, fix arity, explicit indices, uniform parameters and exact repeats. Recursive occurrences are strictly positive direct fields only. Rebuild hidden/plain/child slots. | `kernel_rejects_negative_and_nonuniform_constructor_types`, `recursor_metadata_must_match_constructor_fields`. No general Lean positivity theorem for these Rust declarations. |
| `interface`, `take`, `consume`, [elimination](src/eliminate.rs) | Reconstruct the handler domains, child indices, motives and results of recursors, induction, folds, private family and family-table eliminators. Check large-field eligibility and the actual fold adapter. Compare proposals before normalizing them. | `generated_eliminators_must_realize_the_constructor_rules`, `indexed_handlers_must_use_the_actual_constructor_and_checked_index`, `type_elimination_rechecks_eligibility_and_fixed_result`. Lean `Data` covers specified layouts, not all dependent families. |
| `Fuel`, `Demand`, `reduce`, `compute`, `same_nf`, `finish_step` | [Local reuse](../../docs/REDUCTION-REUSE.md) requires complete structural input equality in one fixed environment/mode. No fresh allocation, literal caches, sub-budget or cutoff in a saved trace. Preserve positive fuel, charge the full cost and propagate the full depth peak. Previously observed names belong to this same header. The [candidate index](../../docs/DEMAND-INDEX.md) is not evidence of equality. | `deep_slot_collisions_preserve_residuals_and_charges`, `repeated_demands_preserve_cutoffs_effects_and_observations`, `equal_buckets_do_not_imply_equal_arguments_or_environments`. Lean `Demand.resume` covers the resource trace, not Rust determinism or [effect detection](../../docs/REDUCTION-REUSE-REVIEW.md). |
| `in_declaration`, `Reductions`, `normalize`, `bind_let`, `pop_let`, `restore_lets` | [Sharing between calls](../../docs/DECLARATION-DEMANDS.md) requires the same observations, mode and fixed prefix. Discard both tables on every change of local substitution, before publishing a declaration and on error. Never import from a seed. Every call starts with fresh fuel. | `declaration_scopes_cover_every_local_substitution_change`, `declaration_demands_follow_let_changes_and_never_enter_a_seed`, `root_demands_charge_the_new_callers_budget_and_depth`. Lean `DeclarationDemands.reuse` assumes the [reviewed scoping](../../docs/DECLARATION-DEMANDS-REVIEW.md) preserves answers. |
| [Conversion](src/normalize.rs) `subst`, `reduce`, `logical_step`, `same_nf` | Capture avoidance, beta, local substitution, checked delta, annotation erasure, selected branch computation and reflexive transport. Preserve extra arguments. Compare modes, spines and binders structurally. Fuel exhaustion cannot identify distinct residuals. Inert heads, suspended lambdas and Pi itself need no unfolding step; both Pi children share the caller’s budget. Direct non-fold recursors charge selection only when it fires; the scrutinee and remaining spine share the same budget. Consecutive beta steps reuse the visited argument spine and charge each substitution. [Unused arguments](../../docs/DEMAND.md) stay available for substitution, never replaced by placeholders. No elaborator hooks in `Environment`. | `product_children_share_one_budget`, `neutral_elimination_preserves_the_budget_but_selection_spends_it`, `replay_does_not_capture_an_endpoint_when_unfolding_a_global`, `substitution_reconstructs_the_goal_before_it_can_reduce`, `fused_beta_keeps_extra_arguments_and_does_not_capture`. Lean `Red.confluent` and `Converts.after_steps` require modeled reductions; no Rust termination claim. |
| [Representation](src/representation.rs) and `reduce_recursor` | Expose one literal constructor, including the checked successor offset. Delay branches until selection. For indexed children substitute through the checked telescope. Keep neutral computations stuck. | `successor_handlers_cannot_assume_the_refined_index`, `fold_adapter_reuses_formation_of_stuck_dependent_fields`. Compact evaluator loops are separate execution dependencies. |
| [Integer steps](src/integer.rs), [compact workers](../core/src/compact.rs) | Flat linear patterns, exhaustive nonoverlapping cases, simultaneous substitution, saturation, literal projection and no zero divisor. List comparison walks in order with the four checked terminal results. A blocked callback cannot retry by unfolding. | [Integer tests](../verify/src/arithmetic.rs), [list tests](../verify/src/contracts.rs). Lean `Arithmetic.literal_correct`, `Lists.loop_of_contract`, `length_of_contract`. The four integer and two list shortcuts still influence replay. |
| `primitive_step`, `unfold_global` | Only saturated admitted host operations reduce: plain prefix and literal joining. Cache only closed literal manifests in the current mode. | `removed_record_operations_are_neither_admitted_nor_reduced`, [cache test](../verify/src/normalize.rs). Lean `Lists.textEq_correct` covers the plain comparator, not Rust caches. |

[Sparse substitution](../../docs/SPARSE-SUBSTITUTION.md) may retain
arguments only after ruling out matching locals, empty spines and nested
application heads throughout those arguments. Always substitute in the
head; concatenate a newly exposed prefix in order. On scan exhaustion or
possible membership use ordinary substitution. [Formal review](../../docs/SPARSE-SUBSTITUTION-REVIEW.md):
`Canonical.sub_fixed` and `spine_fixed` model structural identity, not the
Rust scan. Tests: `substitution_falls_back_on_late_uses_and_nested_malformed_spines`,
`sparse_substitution_agrees_with_copying_at_budget_boundaries`.

`subst_owned` is an implementation of `subst` on a consumed tree, not a
different substitution rule. It must return the same term **and** advance
the fresh supply identically. Visit a product's range before its domain;
shadowing applies only to the range. Delegate capture and application-spine
rebuilding to `subst`. See `owned_substitution_matches_borrowed_even_on_shadowing_and_nonflat_spines`
and the [differential probe](../../docs/DEMAND.md#profiling-independent-replay).
The comparison is a regression check, not a proof of the Rust traversal.

`primitive_step` may take the owned head and tail vector only on a successful,
fully saturated `ListCons` step. The old argument spine is then discarded;
neutral, partial and overapplied calls must retain it. `finish_step` can move
an owned list of `Nat`/`Text` literals instead of rebuilding it: `reduce` charges one
step for that root and immediately clones each literal without spending fuel,
consulting the environment or opening a binder. Keep that root charge and
use ordinary reduction for exhaustion, the depth boundary and nonliteral
contents. This is not a rule for arbitrary normal forms or constructors.
See `moving_a_constructed_list_matches_reduction_at_the_budget_edges`,
`cons_only_takes_saturated_arguments_and_keeps_both_payloads` and the
[copying control](../../docs/DEMAND.md#reusing-owned-list-results).
The [chain experiment](../../docs/DEMAND.md#can-consecutive-prepends-share-one-allocation)
is opt-in under `test-support` only. Its comparison against a clean check
must run outside the experiment; it is not a production reduction rule.

[Export](../core/src/term.rs), closure usage, wrapper projection, host layout
consumption, evaluator recursion, native output and Nix interchange affect
**what runs**, not which equalities replay admits. They remain dependencies
of execution. No theorem here establishes external IO safety, compiler
correctness, consistency of arbitrary seeds or full Rust/Lean refinement.

### Removal of primitive records

`Schema`, `Record`, `#row.schemaKeys` and `#row.write` have been removed
from admission and the [assumption snapshot](assumptions.txt). With the indexed identity change this leaves
five carriers and 21 executable bindings. The two schema reductions, including
symbolic selection through writes, are gone. No rule replaces them. The
[surface snapshot](surface.txt) drops `Keys` and `Write`, the `small` and
`record_type` methods, and the core variants `Row`, `Record` and `Proj`.
There is no dedicated field formation, typing or projection step left.
`Normalize::large` is still used for elimination eligibility.

[Products](../verify/src/product.nk) use ordinary constructors, including
separate cells for data and proofs. `product_projections_require_the_actual_label_type_and_tail`
mutates projection parameters. [Cross-checks](../verify/src/kernel/crosscheck.rs)
compare normalized product cells against Lean's association lists. These
fixtures do not certify the source transformation or executable decoder.
The native continuation helper table no longer includes a field projection;
its map helpers construct only opaque `KnownMap` bindings.

### Indexed identity review

[Design](../../docs/DERIVATIONS.md) and [Lean model](../../formal/Naktam/Identity.lean).
Two unindexed carriers have been replaced by `#identity.Handle` over a checked
kind with two nullary constructors. Only the family is opaque. `input_handle`
constructs ordinary applications in the derivation map, mixed rows and
scoped slot environment. `output` consumes a producer and returns an artifact;
read, render and persist use the artifact index; node, workspace and image
publication supply producers. No method, conversion rule, tag or runtime
operand was added. The legacy aliases are not consulted to build input types.

`identity_kinds_are_checked_and_legacy_names_are_not_host_carriers` locks the
indices and alias definitions. `replay_distinguishes_handle_indices_even_with_the_same_runtime_arity`
mutates both directions after successful elaboration. `Identity.decode_encode`
and `Identity.encode_decode` compare the two representations; `Identity.selection`
and `Identity.distinct` check the modeled identity distinctions. These do not
verify the Rust implementation, slot reconstruction or external identities.

### Mixed input entry

The compiler no longer rewrites `main` to accept a primitive record. Its
entry argument is an ordinary constructor term over opaque `Store` and `Drv`
slots. Input identity is external: a Naktam term cannot manufacture these
handles or decide which one a manifest supplies. The [product builder](../core/src/product.rs)
pairs labels with their original slot numbers **before** sorting. Its key
ordering and slot mapping are now part of the entry contract and covered by
the [surface guard](../verify/tests/kernel_api.rs). No new kernel method,
term variant, reduction, host signature or compact shortcut was added.

Replay compares the domain with the type reconstructed from the actual
keys and kinds, requires exactly the canonical wiring, then checks the term
by ordinary application. Exact wiring excludes substitutions at equal types.
Slot names have no dots and cannot be declared by a submission. Check for
seed collisions before installation and remove the temporary types before
checking anything else. No slot definitions or reduction rules are installed.
The [evaluator](../eval/src/lib.rs) must supply each symbolic object in the
original order, retaining selected output names. [Execution fixtures](../cli/tests/core.rs)
compare these identities against the manifest in Lean, not a proof of the
builder or runtime. The [native test](../cli/tests/build.rs) covers sharing
and direct and named captures without a store.

### Replay of sequential lets

`let_body` still checks an immediate lambda application, not a new term
form. Opening the entire remaining block for each binder retained a copy
of every suffix. Instead, open each argument under the preceding renamings,
infer it **before** extending the context, and open the final body once.
The replacement locals are distinct and reserved above the entire body.
Consequently one renaming cannot rewrite another's result. Nested binders
that shadow a source ID use ordinary capture-avoiding substitution. The
expected type is outside the renaming; an inferred result is closed in
reverse order with the original opened arguments, not cached normal forms.
Unwind local types and definitions on failure as well as success.

Two traversal changes in [normalization](src/normalize.rs) avoid scanning
every suffix again when opening the surrounding lambda. For a `Local(j)`
replacement, `value.free(i)` is exactly `i == j`, so test it before asking
whether the target occurs under the binder. A collision still requires
the occurrence test and ordinary freshening; compound replacements retain
the body-first check. `zonk` descends through a lambda or an immediate
one-argument lambda application without a preliminary metavariable scan.
Mapping either node on a meta-free term preserves its shape: the application
head is a lambda, and the argument list is neither empty nor flattened.
This performs no beta step. `substitution_still_renames_capturing_binders_and_respects_shadowing`
and `zonking_a_block_resolves_both_sides_without_reducing_the_application`
cover these conditions. The Rust/Lean substitution comparison includes
collisions under both lambdas and dependent products.

`replay_opens_let_chains_in_order_and_closes_dependent_results` checks both
modes, including an invalid unused argument. The [reference comparison](../verify/src/kernel/crosscheck.rs)
includes sequential applications, a bad inner annotation and usage under
blocks. Lean checks the common logical fragment, not Rust's implementation
of renaming or conversion with local definitions. No new rule, fuel allowance,
submission field or erasure mask is involved.

### Known-map replacement

`#map.replace` now takes a GADT product instead of a schema record. The
`IIIPEE` mask erases the layout, element type, manifest and key inclusion
proof. The [checked policy](../verify/src/layout.nk) derives the label
list and payload from that layout. No kernel recognizer interprets it.
`map_replay_checks_keys_element_types_and_the_entire_patch` corrupts the
layout, manifest and actual cells. Lean `Rows.Payload.read` and
`Rows.Manifest.replaceProduct` cover the modeled type and key invariants,
not the decoder. Execution must obtain labels from actual cells and replace
only those bindings, preserving identities and suspended values.

### Derivation environments

`#nix.node` accepts a product of `Text` cells with one policy proof instead
of a schema record with separate type and key proofs. The `IPEEEEEEE` mask
retains the same seven runtime operands. `#map.replace` now references the
same private [layout](../verify/src/layout.nk) names under `#product`; its
mask and contract are unchanged. These are the only two changed assumed
signatures. No kernel rules, recognizers or shortcuts changed.

`node_checks_the_environment_product_and_its_actual_keys` mutates both
adapter and direct host calls. `Rows.Payload.authorized` proves that an
abstract policy on the layout covers every modeled field at the prescribed
type. It does not verify the reserved list or either decoder. The [native
continuation test](../cli/tests/build.rs) checks emitted text and dependency
edges after a deferred read, using a stand-in client and no store.

### Build execution boundary

`Build` is an opaque carrier, not an inductive with a relaxed positivity
check. Its operations have no reduction, proof, evidence or extraction
rule in replay. `bind` consumes the actual checked function at the argument
and result types in the telescope. Neither a failed computation nor an
unavailable artifact supplies a value of the parameter type. Execution is
responsible for these invariants; the kernel never consults a store. See the
slot inventory in TRUST.md and the frozen types in assumptions.txt.

`independent` changed from `Build (Record s)` to `Build` of a checked GADT
product. The `IIEE` mask is unchanged. `independent_replay_keeps_the_product_fields_in_operand_order`
rejects wrong labels and swapped result types. As with `Maybe`,
execution must supply the correct constructor arguments. The [shared pair
builder](../eval/src/residual/product.rs) retains both labels and erases the
type indices. [Build tests](../cli/tests/build.rs) compare text and native
continuations. Lean checks the operand mask, not the runtime construction.

The two additional file operations (`readBytes`, `persistBytes`) describe
raw octets as `List Nat`. Execution must reject non-octets on write. The two
plain conversions (`utf8Bytes`, `decodeUtf8`) have no conversion rule. They
must reject contextual input and return `Nothing` on invalid octets or UTF-8,
respectively. The framing, codecs, typed references and readers are checked
definitions, not new host authorities. No assumed operation decodes a `Store`
or a `Drv` from plain data. The native continuation compiler, Rust toolchain,
Nix RPC protocol and derivation identities are execution trust, not replay.

`#nix.workspace` adds one opaque execution signature, not a logical rule.
Its handler consumes text, contextual argument vectors and octets, and
returns only `Build (List Nat)`. Neither the handler nor its result can
introduce proofs, extract a `Build a` into `a`, or synthesize an identity
from text. Only the enclosing boundary can supply a `Drv`. Scope checking,
operation validation and publication are execution obligations. Filesystem
and command combinators are not individual kernel assumptions.

`linuxX86_64` is admitted after the checked product declarations. Its second
argument changed from nested schema records to nested `#product.Row` types.
The frozen signature records both label lists and cell types. Replay uses
ordinary application checking; `machine_replay_requires_products_at_both_levels`
rejects wrong field types at either level. The `EE` mask and
opaque `NativeImage` result are unchanged. The [decoder](../eval/src/native.rs)
checks plain text and word bounds before native compilation. Lean covers the
argument mask, not the record representation or generated machine code.

`#nix.publishImage` describes a producer of an already compiled executable.
Only embedded `Std.Machine` sees this operation. Execution checks the literal
argument vector against the image arity. Publication neither runs the image
nor reads or registers store objects and has no conversion rule.

## Replayed types for persistence lowering

`Executable.definition_types` exports normalized signatures for definitions
from the replayed declaration order. Its entries come from the kernel's
admitted globals after successful replay. The native persistence compiler
uses these signatures to describe argument layouts. This export adds no
host assumption or conversion rule. Diagnostic type strings and proposed
submission maps remain outside the execution boundary.

Argument marshalling, record demand checks, codec preservation and worker
isolation remain execution obligations. The native regressions in
`crates/cli/tests/build.rs` and the private-store document matrix exercise
this boundary. There is no formal correctness proof of this lowering.

## Shared argument storage (P10)

`Term::App` uses [copy-on-write spines](../core/src/term/spine.rs), covered
by the surface snapshot. An application still has a head and an ordered
sequence, **not** an identity-based proof or an environment-dependent
memo. Shared drafts, admitted terms and executable terms have immutable
children; all writes detach before mutation. Equality remains structural.
The private [support word](../../docs/SPINE-SUPPORT.md) is derived only
from the argument syntax and invalidated before any mutable access. It
can skip unchanged substitution work, not reduction or export. A proven
absence also rules out a free occurrence. Possible hits still need the
scope-aware walk. The disjoint meta flag answers only syntactic `Meta`
presence. The stored word is the complement of the union: zero, including
saturation, supplies no answer. Check the head independently. See the
[storage](../../docs/SPINE-SUPPORT-REVIEW.md) and [query](../../docs/OCCURRENCE-QUERIES-REVIEW.md)
reviews: `SpineSupport.reuse`, `OccurrenceQueries.filter` and `metaFlag`
model syntax, not Rust mutation or bit operations. Tests:
`occurrence_queries_match_full_walks_before_and_after_sharing`,
`saturated_support_and_meta_edits_never_hide_occurrences`,
`support_is_private_to_the_current_contents_not_the_allocation`,
`edits_to_warm_arguments_match_copying_substitution_and_fresh_order`. The [design](../../docs/SHARED-SPINES.md) and [formal
review](../../docs/SHARED-SPINES-REVIEW.md) explain the Lean spine lemmas
and their limits. Regression: `application_clones_share_until_the_first_write_at_each_level`.

## Shared application heads

`Term::App` now stores its head in a separate `Arc`, covered by the
frozen enum. The [design](../../docs/SHARED-HEADS.md) and
[review](../../docs/SHARED-HEADS-REVIEW.md) cover both phases, ownership,
export and `SharedHeads.{isolated,occurrences,fixedHead}`. In `subst` and
`subst_owned`, only a constant or non-target local passes `fixed_head`.
Keep the separate argument check and normal fallback for malformed input,
matching locals, lambda capture and flattening. No pointer-based admission,
fuel discount, inference, new conversion or trusted artifact format.
Regressions: `editing_a_shared_head_leaves_arguments_and_other_owners_intact`,
`substitution_shares_only_fixed_heads_and_still_visits_arguments`, and
`session_matches_fresh_replay_and_never_uses_erased_proof_identity` (now
also mutates only a head while sharing the entire argument vector).

`Reduce::compute` can [retain an inert leaf](../../docs/INERT-HEADS.md)
after the **observed** body miss (except `NatZero`) or let miss used for
argument prediction. A present but opaque body is not a miss. Still visit
the head depth after arguments, and still try all application rules. The
[review](../../docs/INERT-HEADS-REVIEW.md) relates `InertHeads.miss` and
`visit` to the fixed maps and cutoff behavior. Tests:
`inert_head_is_retained_only_while_unbound`,
`missing_body_does_not_skip_dispatch_or_the_head_visit` and
`repeated_demands_preserve_cutoffs_effects_and_observations`.
