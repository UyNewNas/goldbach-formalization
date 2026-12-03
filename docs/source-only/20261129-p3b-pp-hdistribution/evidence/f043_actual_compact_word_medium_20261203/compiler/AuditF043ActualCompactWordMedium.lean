import ImbalancedChen.P3BActualCompactWWordMedium
import Lean

#print axioms ImbalancedChen.P5Z.ActualCompactWWordMedium.eventually_actual_compact_word_medium
#print axioms ImbalancedChen.P5Z.ActualCompactWWordMedium.eventually_actual_compact_W_word_medium
#print axioms ImbalancedChen.P5Z.ActualCompactSelectedWordMedium.eventually_actual_compact_selected_word_medium
#print axioms ImbalancedChen.P5Z.ActualCompactLeadingWordMedium.eventually_actual_compact_leading_word_medium

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactWWordMedium.eventually_actual_compact_word_medium,
    `ImbalancedChen.P5Z.ActualCompactWWordMedium.eventually_actual_compact_W_word_medium,
    `ImbalancedChen.P5Z.ActualCompactSelectedWordMedium.eventually_actual_compact_selected_word_medium,
    `ImbalancedChen.P5Z.ActualCompactLeadingWordMedium.eventually_actual_compact_leading_word_medium]
  let accepted : Array Name := #[
    `ImbalancedChen.Part3.ActualWGapInitialization.actual_full_winner_six_cases,
    `ImbalancedChen.actualExtendedThirdSelectedPair_wholeCell,
    `ImbalancedChen.actualExtendedThirdSelectedBase_pointwise,
    `ImbalancedChen.actualDwell_selected_prefix_budget,
    `ImbalancedChen.actualDwell_selected_p1p3_budget,
    `ImbalancedChen.actualDwell_selected_p2p3_budget,
    `ImbalancedChen.Part3.ActualWSameKeyMonomials.actual_W_gap_same_key_monomials,
    `ImbalancedChen.Part3.ActualWCloseSameKeyMonomials.actual_W_close_same_key_monomials,
    `ImbalancedChen.Part3.ActualRowZeroSmallKeyword.head_program_key_monomials,
    `ImbalancedChen.selectedPair_monomials]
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
  liftIO <| IO.FS.writeFile "f043_compact_word_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_COMPACT_WORD_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

