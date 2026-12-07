import ImbalancedChen.P3BActualTaggedHighConductorSubhalfRemainder
import Lean

/-! Read-only type/value closure of the actual new smooth PP consumer. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.alphaEnergy_le,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.betaEnergy_le,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.medium_lengths_lower,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.actual_conductor_prefix_data,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_highConductor_logBudget,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.actual_high_shell_le_energy,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.highDiscrepancy_norm_sum_le_shell_energy,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.highDiscrepancy_norm_sum_le_four_terms,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.modeHighRemainder_sub_above_le_pool,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_owner_highSubhalf_logAccuracy,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_modeHighRemainder_sub_above_logAccuracy,
    ``ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_high_conductor_above_remainder]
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
        if (`ImbalancedChen).isPrefixOf m then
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
  for n in #[
      `ImbalancedChen.P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences,
      `ImbalancedChen.P3BActualTaggedSmoothRemainder.lowDiscrepancy_pool_le,
      `ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_one_or_wide_two_brun_remainder] do
    unless queued.contains n do throwError "Expected accepted supplier absent: {n}"
  let report := Json.mkObj [
    ("root", Json.str root.toString),
    ("visited", toJson queued.size),
    ("type_references", toJson typeRefs.size),
    ("value_references", toJson valueRefs.size),
    ("unresolved", Json.arr #[]),
    ("axioms", Json.arr ((axioms.qsort Name.lt).map fun n => Json.str n.toString)),
    ("project_declarations", toJson projectEdges.size),
    ("project_modules", Json.arr ((modules.toArray.qsort Name.lt).map fun n => Json.str n.toString))]
  liftIO <| IO.println s!"CLOSURE {report.compress}"
  liftIO <| IO.FS.writeFile "subhalf-closure.json" (report.pretty ++ "\n")
  liftIO <| IO.FS.writeFile "subhalf-project-edges.json" ((Json.arr projectEdges).compress ++ "\n")

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_high_conductor_above_remainder
