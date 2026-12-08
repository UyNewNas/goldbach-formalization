import HolomorphicAssemblyApplicationCheck
import Lean
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209
open private forms_linearMap_basis_energy_eq oldspace_divisor_loss
  from ImbalancedChen.Part3ActualHolomorphicPacketAssembly
open private checked_original_holomorphic_formsBasis_cut
  from HolomorphicAssemblyApplicationCheck

/-! Original fixed-weight full Petersson-basis application: complete type/value
closure, followed by a separate project proof-value reachability check.
Type references do not certify consumption. Complete H/S03/F041 stays open. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[
    ``forms_linearMap_basis_energy_eq,
    ``formsBasis_packet_eq_sum_oldspaces,
    ``oldspace_divisor_loss,
    ``holomorphic_formsBasis_packet_le,
    ``checked_original_holomorphic_formsBasis_cut]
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
        if (`ImbalancedChen).isPrefixOf m || m == `HolomorphicAssemblyApplicationCheck then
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
  let accepted := #[
    ``holomorphic_oldspace_packet_le,
    ``packetMap,
    ``printedCoeffMap,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.formsBasis,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.raw,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff,
    `ImbalancedChen.Part3.Gamma0ActualCuspsSourceOnly.cuspOneMatrix,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.peterssonNorm,
    `ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.sectionMap,
    `P3Period64NativeReconstructionSourceOnly.e_add]
  -- This traversal follows only the recorded project proof-value edges.
  -- In particular, no type edge from the full audit above is admitted here.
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
  -- Preserve the raw graph for diagnosis even when a required path fails.
  -- The success closure below is written only after every assertion passes.
  liftIO <| IO.FS.writeFile "holomorphic-assembly-project-edges.json" ((Json.arr projectEdges).compress ++ "\n")
  for n in roots do
    unless valueQueued.contains n do
      throwError "Missing project proof-value path to new root (type-only is insufficient): {n}"
  for n in accepted do
    unless valueQueued.contains n do
      throwError "Missing project proof-value path to accepted supplier (type-only is insufficient): {n}"
  let report := Json.mkObj [
    ("root", Json.str root.toString),
    ("direct_root_count", toJson roots.size),
    ("consumption_edge_kind", Json.str "project_value_only"),
    ("accepted_suppliers_consumed", Json.arr (accepted.map fun n => Json.str n.toString)),
    ("project_value_reachable_constants", toJson valueQueued.size),
    ("visited", toJson queued.size),
    ("type_references", toJson typeRefs.size),
    ("value_references", toJson valueRefs.size),
    ("unresolved", Json.arr #[]),
    ("axioms", Json.arr ((axioms.qsort Name.lt).map fun n => Json.str n.toString)),
    ("project_declarations", toJson projectEdges.size),
    ("project_modules", Json.arr ((modules.toArray.qsort Name.lt).map fun n => Json.str n.toString))]
  liftIO <| IO.println s!"CLOSURE {report.compress}"
  liftIO <| IO.FS.writeFile "holomorphic-assembly-closure.json" (report.pretty ++ "\n")

#print axioms holomorphic_formsBasis_packet_le
#print axioms checked_original_holomorphic_formsBasis_cut

end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
