import ImbalancedChen.P3BActualCompactFallbackMedium
import Lean

#print axioms ImbalancedChen.P4AActualMediumProductCeiling.physical_ceiling
#print axioms ImbalancedChen.P5Z.ActualCompactFallback.compact_unpaid_outside_medium

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P4AActualMediumProductCeiling.physical_ceiling,
    `ImbalancedChen.P5Z.ActualCompactFallback.compact_unpaid_outside_medium]
  let accepted : Array Name := #[
    `ImbalancedChen.actualExtendedThirdCompactUpperPolicy_inactive,
    `ImbalancedChen.mem_firstExitRetainedModuli_iff_validSelection,
    `ImbalancedChen.smallRoughRho_mul,
    `ImbalancedChen.smallRough_factorization_unique,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.shortOrRankTwoModuli,
    `ImbalancedChen.UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained]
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
  liftIO <| IO.FS.writeFile "f043_actual_compact_fallback_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_COMPACT_FALLBACK_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

