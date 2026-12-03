import ImbalancedChen.P3BActualCompactPresieveAlignment
import Lean

#print axioms ImbalancedChen.P3BActualCompactPresieveAlignment.attachedUpperCoefficient_lt_bufferedCap
#print axioms ImbalancedChen.P3BActualCompactPresieveAlignment.exists_compact_presieve_aligned

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualCompactPresieveAlignment.attachedUpperCoefficient_lt_bufferedCap,
    `ImbalancedChen.P3BActualCompactPresieveAlignment.exists_compact_presieve_aligned]
  let accepted : Array Name := #[
    `ImbalancedChen.exists_actualSmallRoughRho_density_le_full_reserve,
    `ImbalancedChen.mem_firstExitDepthFrontier_thirdCapped_valid,
    `ImbalancedChen.mem_firstExitRetainedModuli_iff_validSelection,
    `ImbalancedChen.actualSmallRoughRho_ne_zero_factors,
    `ImbalancedChen.actualExtendedThirdPhysicalGamma_le_envelope,
    `ImbalancedChen.actualExtendedThirdCompactInitialPolicy_first_iff]
  for n in accepted do
    unless (env.find? n).isSome do throwError "Missing frontier {n}"
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_compact_presieve_alignment_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_COMPACT_PRESIEVE_ALIGNMENT_GRAPH_WRITTEN nodes={nodes.size}"

