import ImbalancedChen.Part3ActualCriticalCuspEvaluation
import Lean

#print axioms ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.ordinary_meromorphic
#print axioms ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.criticalD_meromorphic
#print axioms ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.cuspFamily_meromorphic
#print axioms ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.countable_dependence
#print axioms ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.ae_native_cusps_independent

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.ordinary_meromorphic, `ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.criticalD_meromorphic, `ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.cuspFamily_meromorphic, `ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.countable_dependence, `ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110.ae_native_cusps_independent]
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
  liftIO <| IO.FS.writeFile "f041_native_cusp_independence_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NATIVE_CUSP_INDEPENDENCE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
