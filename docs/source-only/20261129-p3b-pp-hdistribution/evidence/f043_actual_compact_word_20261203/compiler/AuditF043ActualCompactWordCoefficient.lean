import ImbalancedChen.P3BActualCompactWordCoefficient
import Lean

#print axioms ImbalancedChen.P5Z.ActualCompactWordCoefficient.compact_word_valid_iff_cubes
#print axioms ImbalancedChen.P5Z.ActualCompactWordCoefficient.attachedUpperCoefficient_eq_cell_word_mask
#print axioms ImbalancedChen.P5Z.ActualCompactWordCoefficient.wordFitsCell_iff_log
#print axioms ImbalancedChen.P5Z.ActualCompactWordCoefficient.cell_word_rank_lt
#print axioms ImbalancedChen.P5Z.ActualCompactWordCoefficient.sum_attachedUpperCoefficient_high_rank_eq_cell_words
#print axioms ImbalancedChen.P3BActualCompactPresieveAlignment.valid_word_third_active_of_presieve
#print axioms ImbalancedChen.P3BActualCompactPresieveAlignment.exists_compact_presieve_aligned

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactWordCoefficient.compact_word_valid_iff_cubes,
    `ImbalancedChen.P5Z.ActualCompactWordCoefficient.attachedUpperCoefficient_eq_cell_word_mask,
    `ImbalancedChen.P5Z.ActualCompactWordCoefficient.wordFitsCell_iff_log,
    `ImbalancedChen.P5Z.ActualCompactWordCoefficient.cell_word_rank_lt,
    `ImbalancedChen.P5Z.ActualCompactWordCoefficient.sum_attachedUpperCoefficient_high_rank_eq_cell_words,
    `ImbalancedChen.P3BActualCompactPresieveAlignment.valid_word_third_active_of_presieve,
    `ImbalancedChen.P3BActualCompactPresieveAlignment.exists_compact_presieve_aligned]
  let accepted : Array Name := #[
    `ImbalancedChen.actualExtendedThirdCompactUpperPolicy_on_cell,
    `ImbalancedChen.actualExtendedThirdCompactCell_prime_firstCube,
    `ImbalancedChen.firstExitValidSelection_ordinaryParityRosser_iff,
    `ImbalancedChen.mem_firstExitRetainedModuli_iff_validSelection,
    `ImbalancedChen.smallRough_factorization_unique,
    `ImbalancedChen.smallRoughRho_mul,
    `ImbalancedChen.exists_actualSmallRoughRho_density_le_full_reserve]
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
  liftIO <| IO.FS.writeFile "f043_actual_compact_word_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_COMPACT_WORD_GRAPH_WRITTEN nodes={nodes.size}"

