import ImbalancedChen.Part3ActualOldformFrickeChart
import ImbalancedChen.Part3ActualCharacterOriginalCuspFourier
import ImbalancedChen.Part3OriginalCharacterTraceRowPhysical
import Lean

#print axioms ImbalancedChen.Part3.LevelOldformFricke20261026a.fricke_action_coe
#print axioms ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.oldform_invariant
#print axioms ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.infinity_fourier
#print axioms ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.oldform_fricke
#print axioms ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.original_cuspOne_fourier
#print axioms ImbalancedChen.Part3.OriginalCharacterTraceRow20261110.physical_infinity_whittaker
#print axioms ImbalancedChen.Part3.OriginalCharacterTraceRow20261110.physical_whittaker

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.LevelOldformFricke20261026a.fricke_action_coe, `ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.oldform_invariant, `ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.infinity_fourier, `ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.oldform_fricke, `ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110.original_cuspOne_fourier, `ImbalancedChen.Part3.OriginalCharacterTraceRow20261110.physical_infinity_whittaker, `ImbalancedChen.Part3.OriginalCharacterTraceRow20261110.physical_whittaker]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_ordinary_character_row_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_ORDINARY_CHARACTER_ROW_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
