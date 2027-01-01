import Naktam
import Lean

open Naktam
#print axioms InertHeads.miss
#print axioms InertHeads.visit
#print axioms SharedHeads.isolated
#print axioms SharedHeads.occurrences
#print axioms SharedHeads.fixedHead
#print axioms OccurrenceQueries.necessary
#print axioms OccurrenceQueries.filter
#print axioms OccurrenceQueries.metaFlag
#print axioms DemandIndex.selected
#print axioms DemandIndex.independent
#print axioms SpineSupport.absent
#print axioms SpineSupport.reuse
#print axioms DeclarationDemands.same_reads
#print axioms DeclarationDemands.reuse
#print axioms Demand.replay
#print axioms Demand.nested
#print axioms Demand.resume
#print axioms CheckExport.success
#print axioms CheckExport.preserved
#print axioms CheckExport.validate
#print axioms Canonical.faithful
#print axioms Canonical.spine_append
#print axioms Canonical.spine_sub
#print axioms Canonical.sub_fixed
#print axioms Canonical.spine_fixed
#print axioms Canonical.spine_decode
#print axioms HasType.sub
#print axioms check_sound
#print axioms check_closed
#print axioms Batch.sound
#print axioms Batch.client
#print axioms Batch.replay_append
#print axioms Batch.resume
#print axioms Batch.resumed_client
#print axioms Observations.rejoin
#print axioms Observations.versions
#print axioms FreshSupply.compare
#print axioms FreshSupply.advance
#print axioms FreshSupply.resume
#print axioms Red.confluent
#print axioms Converts.after_steps
#print axioms type_not_small
#print axioms beta_preserves
#print axioms preservation
#print axioms regularity
#print axioms small_product
#print axioms Data.accepts_sound
#print axioms Lists.fold_correct
#print axioms Lists.loop_rec
#print axioms Arithmetic.loop_rec
#print axioms Lists.loop_of_contract
#print axioms Lists.loop_correct
#print axioms Lists.length_of_contract
#print axioms Lists.length_pass
#print axioms Lists.guarded_correct
#print axioms Lists.textEq_correct
#print axioms Evidence.sound
#print axioms Evidence.subst_typed
#print axioms Evidence.trace_iff
#print axioms Evidence.Run.expand
#print axioms Arithmetic.compact_correct
#print axioms Arithmetic.literal_correct
#print axioms Arithmetic.Expr.simplify_sound
#print axioms Arithmetic.Expr.step_sound
#print axioms Data.eliminate
#print axioms Arithmetic.Expr.transportIndex_roundtrip
#print axioms Data.familySignature_kind
#print axioms Data.indexedSignature_kind
#print axioms Data.familyTable_no_resize
#print axioms Data.family_no_resize
#print axioms Data.fold_node
#print axioms Data.history_read
#print axioms Data.compileTypes_select
#print axioms Data.selectType_history
#print axioms Data.Dependent.history_read
#print axioms Data.ProofHistory.induction
#print axioms Data.coverage
#print axioms Data.select_compiled
#print axioms Data.dispatch_node
#print axioms Data.Indexed.select_payload
#print axioms Rows.Fits.overlay
#print axioms Rows.Fits.transfer
#print axioms Rows.transfer_overlay
#print axioms Rows.Manifest.replace
#print axioms Rows.Payload.read
#print axioms Rows.Payload.authorized
#print axioms Rows.Manifest.replaceProduct
#print axioms Rows.probe_get
#print axioms Rows.probe_lookup
#print axioms erase_observation
#print axioms stripTransport_observation
#print axioms Payload.partial_apply
#print axioms Payload.observation
#print axioms Host.partial_apply
#print axioms Host.operand_count
#print axioms Identity.decode_encode
#print axioms Identity.encode_decode
#print axioms Identity.selection
#print axioms Identity.distinct
#print axioms Handler.partial_apply
#print axioms Handler.observation

open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Naktam |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
    unless info matches .thmInfo _ | .defnInfo _ do continue
    for dep in ← collectAxioms name do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "{name} depends on {dep}"
    count := count + 1
  if count == 0 then throwError "no theorems audited"
  logInfo m!"Audited {count} theorems and definitions in Naktam modules"
