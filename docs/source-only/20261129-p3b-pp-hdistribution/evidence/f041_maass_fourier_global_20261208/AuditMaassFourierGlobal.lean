import MaassFourierBasisApplicationCheck
import Lean
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001
open private native_cusp_fourier_row checked_original_b15_from_native_cusp_PDE
  from MaassFourierBasisApplicationCheck

/-! Read-only type/value closure of the same-representative global Fourier
row and its actual application to the unchanged original B15 consumer. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.actual_normalized_cusp_frameFourier_eq_unique_imaginaryK,
    ``native_cusp_fourier_row,
    ``checked_original_b15_from_native_cusp_PDE]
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
        if (`ImbalancedChen).isPrefixOf m || m == `MaassFourierBasisApplicationCheck then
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
    `ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.actual_nonzero_coefficient_eq_unique_imaginaryK,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalized_cusp_quotient_raw_strip_energy,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actual_nonzero_coefficient_eq_realK,
    `ImbalancedChen.Part3.M001.f041B15_opposite_trace_of_maass_basis]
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
  liftIO <| IO.FS.writeFile "maass-global-closure.json" (report.pretty ++ "\n")
  liftIO <| IO.FS.writeFile "maass-global-project-edges.json" ((Json.arr projectEdges).compress ++ "\n")

#print axioms ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.actual_normalized_cusp_frameFourier_eq_unique_imaginaryK
#print axioms native_cusp_fourier_row
#print axioms checked_original_b15_from_native_cusp_PDE

end ImbalancedChen.Part3.M001
