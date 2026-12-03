import ImbalancedChen.P3BActualCompactLeadingWordMedium
import Lean

#print axioms ImbalancedChen.P5Z.ActualCompactLeadingWordMedium.eventually_actual_compact_leading_word_medium
#print axioms ImbalancedChen.Part3.ActualRowZeroSmallKeyword.head_program_key_monomials

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P5Z.ActualCompactLeadingWordMedium.eventually_actual_compact_leading_word_medium]
  let accepted : Array Name := #[
    `ImbalancedChen.Part3.ActualCompactAllRankSupport.upper_set_dwell_support,
    `ImbalancedChen.Part3.ActualCompactInitialSupport.physical_support_upper_local,
    `ImbalancedChen.actualExtendedThirdSelectedBase_pointwise,
    `ImbalancedChen.actualExtendedThirdBaseParameter_range,
    `ImbalancedChen.selectedPair_monomials,
    `ImbalancedChen.actualSmallRosserMinus_active,
    `ImbalancedChen.actualSmallRosserPlus_active]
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
  liftIO <| IO.FS.writeFile "f043_compact_leading_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_COMPACT_LEADING_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

