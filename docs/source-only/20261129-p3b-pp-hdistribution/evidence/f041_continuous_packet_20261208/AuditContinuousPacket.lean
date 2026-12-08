import ContinuousPacketApplicationCheck
import Lean
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
open ActualContinuousCoprimeRemoval20261208
open OriginalContinuousCuspGram20261110
open private regularPacket_memLp_of_sieve continuous_sum_integral
  regularPacket_integral_combine regularPacket_of_discrete_and_pointwise_continuous
  channel_coefficient_removal native_packet_pointwise
  from ImbalancedChen.P3BM001ActualContinuousPacket
open private native_energy_le_of_channel_rows
  from ImbalancedChen.Part3ActualContinuousPacketGram
open private checked_f041_from_discrete_packet_and_classical_bounds
  from ContinuousPacketApplicationCheck

/-! Read-only transitive type/value closure of the original F041 consumer
with its continuous packet supplied by the actual coefficient and full cusp Gram proofs. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[
    ``principal_dilation_removal,
    ``principal_multiplier_bound,
    ``character_infinity_removal,
    ``marked_native_mass_eq,
    ``native_energy_le_of_channel_rows,
    ``channel_coefficient_removal,
    ``native_packet_pointwise,
    ``continuous_packet_pointwise,
    ``regularPacket_memLp_of_sieve,
    ``continuous_sum_integral,
    ``regularPacket_integral_combine,
    ``regularPacket_of_discrete_and_pointwise_continuous,
    ``regularPacket_of_discrete,
    ``checked_f041_from_discrete_packet_and_classical_bounds]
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
  let mut pending := #[root]
  let mut queued : Std.HashSet Name := (∅ : Std.HashSet Name).insert root
  let mut index := 0
  let mut typeRefs : Std.HashSet Name := ∅
  let mut valueRefs : Std.HashSet Name := ∅
  let mut unresolved : Array Name := #[]
  let mut axioms : Array Name := #[]
  let mut projectEdges : Array Json := #[]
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
        if (`ImbalancedChen).isPrefixOf m || m == `ContinuousPacketApplicationCheck then
          modules := modules.insert m
          projectEdges := projectEdges.push <| Json.mkObj [
            ("declaration", Json.str n.toString),
            ("module", Json.str m.toString),
            ("type", Json.arr (ts.map fun x => Json.str x.toString)),
            ("value", Json.arr (vs.map fun x => Json.str x.toString))]
  unless unresolved.isEmpty do throwError "Unresolved references {unresolved.toList}"
  for n in axioms do
    unless n == `propext || n == `Classical.choice || n == `Quot.sound do
      throwError "Unexpected axiom {n}"
  for n in roots do
    unless queued.contains n do throwError "New supplier is not consumed: {n}"
  let accepted := #[
    `ImbalancedChen.Part3.ActualYoungFormalClass20261110.unit_orthogonality,
    `ImbalancedChen.Part3.M001.divisor_pow_subpower,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.sourceTrace_of_classical_bounds,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.sourceTrace,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs]
  for n in accepted do
    unless queued.contains n do throwError "Expected accepted supplier absent: {n}"
  let report := Json.mkObj [
    ("root", Json.str root.toString),
    ("accepted_suppliers_consumed", Json.arr (accepted.map fun n => Json.str n.toString)),
    ("visited", toJson queued.size),
    ("type_references", toJson typeRefs.size),
    ("value_references", toJson valueRefs.size),
    ("unresolved", Json.arr #[]),
    ("axioms", Json.arr ((axioms.qsort Name.lt).map fun n => Json.str n.toString)),
    ("project_declarations", toJson projectEdges.size),
    ("project_modules", Json.arr ((modules.toArray.qsort Name.lt).map fun n => Json.str n.toString))]
  liftIO <| IO.println s!"CLOSURE {report.compress}"
  liftIO <| IO.FS.writeFile "continuous-packet-closure.json" (report.pretty ++ "\n")
  liftIO <| IO.FS.writeFile "continuous-packet-project-edges.json" ((Json.arr projectEdges).compress ++ "\n")

#print axioms continuous_packet_pointwise
#print axioms regularPacket_of_discrete
#print axioms checked_f041_from_discrete_packet_and_classical_bounds

end ImbalancedChen.Part3.M001.F041Drappeau20261203
