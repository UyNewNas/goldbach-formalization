import ImbalancedChen.Part3ActualCharacterAllRowsFourier
import ImbalancedChen.Part3ActualCharacterCompletedFourier
import Lean

#print axioms ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_all_c
#print axioms ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_nat_c
#print axioms ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_zero
#print axioms ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_divisor
#print axioms ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.physical_completed_coefficient

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_all_c, `ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_nat_c, `ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_zero, `ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.latticeFourier_divisor, `ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110.physical_completed_coefficient]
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
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_character_fourier_coefficients_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_CHARACTER_FOURIER_COEFFICIENTS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
