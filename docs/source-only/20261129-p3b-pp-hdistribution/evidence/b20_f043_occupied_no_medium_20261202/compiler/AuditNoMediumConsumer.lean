import ImbalancedChen.P3BActualNoMediumRetainedModes
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option pp.proofs false

#check @ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
#check @ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy
#print axioms ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
#print axioms ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy
#print axioms ImbalancedChen.P3BActualTwoLongProfile.eventually_occupied_chartRoughness_brun_budget
#print axioms ImbalancedChen.P3BActualTwoLongFibres.eventually_modeBlockError_eq_twoLongJointSignedError

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy,
    `ImbalancedChen.P3BActualTwoLongProfile.eventually_occupied_chartRoughness_brun_budget,
    `ImbalancedChen.P3BActualTwoLongFibres.eventually_modeBlockError_eq_twoLongJointSignedError]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n ||
      (env.getModuleIdxFor? n).any fun idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "no_medium_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"NO_MEDIUM_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
