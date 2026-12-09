import SieveApplicationCheck
import Lean
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
open private s05_original_scalar_budget native_signed_energy_eq_printed original_cut_energy_decomposition
  from ImbalancedChen.Part3ActualRegularSieveApplication
open ActualContinuousCoefficientMeasurable20261209 (printedR_measurable)
open private checked_f041_from_original_sieve_components
  from SieveApplicationCheck

open private regularPacket_memLp_of_sieve
  from ImbalancedChen.P3BM001ActualContinuousPacket
open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

/-! Registered S05 component application: complete type/value closure and
separate project proof-value reachability. Both source roots and the actual
original F041 consumer are checked. Reducible aliases are observed without
inventing value paths; original raw classical inputs remain explicit. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[
    ``printedR_measurable,
    ``s05_original_scalar_budget,
    ``native_signed_energy_eq_printed,
    ``original_cut_energy_decomposition,
    ``regularSieve_of_classical_components,
    ``checked_f041_from_original_sieve_components]
  for root in roots do
    liftIO <| IO.println s!"AUDIT_ROOT {root.toString}"
    let some ci := env.checked.get.find? root | throwError "Missing root {root}"
    let some v := ci.value? (allowOpaque := true) | throwError "Missing proof {root}"
    let ts := ci.type.getUsedConstants
    let vs := v.getUsedConstants
    liftIO <| IO.println (Json.mkObj [
      ("root", Json.str root.toString),
      ("direct_type", Json.arr (ts.map fun x => Json.str x.toString)),
      ("direct_value", Json.arr (vs.map fun x => Json.str x.toString))]).compress
  let root := roots.back!
  let mut pending := roots
  let mut queued : Std.HashSet Name := ∅
  for n in roots do
    queued := queued.insert n
  let mut index := 0
  let mut typeRefs : Std.HashSet Name := ∅
  let mut valueRefs : Std.HashSet Name := ∅
  let mut unresolved : Array Name := #[]
  let mut axioms : Array Name := #[]
  let mut projectEdges : Array Json := #[]
  let mut projectValueEdges : Std.HashMap Name (Array Name) := ∅
  let mut modules : Std.HashSet Name := ∅
  while index < pending.size do
    let n := pending[index]!
    index := index + 1
    if index % 10000 == 0 then
      liftIO <| IO.println s!"CLOSURE_PROGRESS visited={index} queued={pending.size} current={n.toString}"
    match env.checked.get.find? n with
    | none => unresolved := unresolved.push n
    | some ci =>
      let ts := ci.type.getUsedConstants
      let vs := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants
        | none => #[]
      for k in ts do
        typeRefs := typeRefs.insert k
        unless queued.contains k do
          queued := queued.insert k
          pending := pending.push k
      for k in vs do
        valueRefs := valueRefs.insert k
        unless queued.contains k do
          queued := queued.insert k
          pending := pending.push k
      match ci with
      | .axiomInfo _ => axioms := axioms.push n
      | .inductInfo i =>
        for k in i.ctors do
          unless queued.contains k do
            queued := queued.insert k
            pending := pending.push k
      | _ => pure ()
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx]!
        if (`ImbalancedChen).isPrefixOf m || m == `SieveApplicationCheck then
          modules := modules.insert m
          projectValueEdges := projectValueEdges.insert n vs
          projectEdges := projectEdges.push <| Json.mkObj [
            ("declaration", Json.str n.toString),
            ("module", Json.str m.toString),
            ("type", Json.arr (ts.map fun x => Json.str x.toString)),
            ("value", Json.arr (vs.map fun x => Json.str x.toString))]
  unless unresolved.isEmpty do throwError "Unresolved references {unresolved.toList}"
  for n in axioms do
    unless n == `propext || n == `Classical.choice || n == `Quot.sound do
      throwError "Unexpected axiom {n}"
  let definitions : Array Name := #[]
  let accepted := #[
    `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_eq_geometric,
    `ImbalancedChen.Part3.ActualContinuousCriticalPrefactor20261202.critical_prefactor_norm_sq,
    ``regularPacket_of_maass,
    ``holomorphic_packet_integral_le,
    `ImbalancedChen.Part3.ActualHolomorphicPacket20261209.holomorphic_formsBasis_packet_le,
    `ImbalancedChen.Part3.ActualHolomorphicPacket20261209.holomorphic_oldspace_packet_le,
    `ImbalancedChen.Part3.M001.divisor_pow_subpower,
    ``regularPacket_of_discrete,
    ``regularPacket_memLp_of_sieve,
    ``continuous_packet_pointwise,
    ``sourceTrace_of_classical_bounds,
    ``f041RestrictedMedium_of_classical_spectral_inputs]
  -- Follow only recorded project proof values, never type references.
  let mut valuePending := #[root]
  let mut valueQueued : Std.HashSet Name := (∅ : Std.HashSet Name).insert root
  let mut valueIndex := 0
  while valueIndex < valuePending.size do
    let n := valuePending[valueIndex]!
    valueIndex := valueIndex + 1
    for k in projectValueEdges.getD n #[] do
      unless valueQueued.contains k do
        valueQueued := valueQueued.insert k
        valuePending := valuePending.push k
  -- Observe these definitions without adding their values as graph roots.
  -- Neither absence nor a type-only occurrence establishes an unfolding.
  let aliases := #[
    ``HolomorphicIndex,
    ``holomorphicMeasure,
    ``regularDiscreteMeasure,
    ``regularMeasure,
    ``sourceTrace,
    ``signedRow,
    ``regularHeight,
    ``dephase,
    ``classicalSieveInterval,
    ``classicalMaassEnergy,
    ``classicalHolomorphicEnergy,
    ``classicalContinuousEnergy,
    ``classicalSieveConstant]
  let mut aliasRecords : Array Json := #[]
  for n in aliases do
    let some ci := env.checked.get.find? n | throwError "Missing observed alias {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing alias module {n}"
    let m := env.header.moduleNames[idx]!
    let ts := ci.type.getUsedConstants
    let vs := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let record := Json.mkObj [
      ("declaration", Json.str n.toString),
      ("module", Json.str m.toString),
      ("in_type_and_value_closure", toJson (queued.contains n)),
      ("project_value_reachable", toJson (valueQueued.contains n)),
      ("direct_type", Json.arr (ts.map fun k => Json.str k.toString)),
      ("direct_value", Json.arr (vs.map fun k => Json.str k.toString)),
      ("non_value_path_policy", Json.str "No path claimed; unfolding is not inferred from absence")]
    aliasRecords := aliasRecords.push record
    liftIO <| IO.println s!"ALIAS {record.compress}"
  -- Save actual edges even when a required consumption check fails.
  liftIO <| IO.FS.writeFile "sieve-application-project-edges.json" ((Json.arr projectEdges).compress ++ "\n")
  for n in roots do
    unless valueQueued.contains n do
      throwError "Missing project proof-value path to new root (type-only is insufficient): {n}"
  for n in definitions do
    unless valueQueued.contains n do
      throwError "Missing project proof-value path to actual definition (type-only is insufficient): {n}"
  for n in accepted do
    unless valueQueued.contains n do
      throwError "Missing project proof-value path to original supplier (type-only is insufficient): {n}"
  let report := Json.mkObj [
    ("root", Json.str root.toString),
    ("direct_root_count", toJson roots.size),
    ("consumption_edge_kind", Json.str "project_value_only"),
    ("new_definitions_consumed", Json.arr (definitions.map fun n => Json.str n.toString)),
    ("accepted_suppliers_consumed", Json.arr (accepted.map fun n => Json.str n.toString)),
    ("definitional_alias_observations", Json.arr aliasRecords),
    ("project_value_reachable_constants", toJson valueQueued.size),
    ("visited", toJson queued.size),
    ("type_references", toJson typeRefs.size),
    ("value_references", toJson valueRefs.size),
    ("unresolved", Json.arr #[]),
    ("axioms", Json.arr ((axioms.qsort Name.lt).map fun n => Json.str n.toString)),
    ("project_declarations", toJson projectEdges.size),
    ("project_modules", Json.arr ((modules.toArray.qsort Name.lt).map fun n => Json.str n.toString))]
  liftIO <| IO.println s!"CLOSURE {report.compress}"
  liftIO <| IO.FS.writeFile "sieve-application-closure.json" (report.pretty ++ "\n")

#print axioms printedR_measurable
#print axioms regularSieve_of_classical_components
#print axioms checked_f041_from_original_sieve_components

end ImbalancedChen.Part3.M001.F041Drappeau20261203
