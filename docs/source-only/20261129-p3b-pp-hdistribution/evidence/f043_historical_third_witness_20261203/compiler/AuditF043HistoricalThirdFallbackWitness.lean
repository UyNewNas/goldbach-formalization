import ImbalancedChen.P3BHistoricalThirdFallbackWitness
import Lean

#print axioms ImbalancedChen.P3BHistoricalThirdFallbackWitness.historical_word_outside_medium
#print axioms ImbalancedChen.P3BHistoricalThirdFallbackWitness.rho_one_of_even_raw_word

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BHistoricalThirdFallbackWitness.historical_word_outside_medium,
    `ImbalancedChen.P3BHistoricalThirdFallbackWitness.rho_one_of_even_raw_word]
  let accepted : Array Name := #[
    `ImbalancedChen.HistoricalThirdCoarse.rawLevel_outside,
    `ImbalancedChen.HistoricalThirdCoarse.policy_through_two,
    `ImbalancedChen.P4AActualMediumProductCeiling.physical_ceiling,
    `ImbalancedChen.P4AUpperTaggedParityCompiler.outer_of_raw,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.rho_at_product]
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
  liftIO <| IO.FS.writeFile "f043_historical_third_witness_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_HISTORICAL_THIRD_WITNESS_GRAPH_WRITTEN nodes={nodes.size}"

