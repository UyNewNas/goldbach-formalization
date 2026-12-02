import ImbalancedChen.Part3ActualIncompleteCriticalColumnNorms
import Lean

#print axioms ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.critical_parameters
#print axioms ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.entry_eq_matrix
#print axioms ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.column_norm_sq
#print axioms ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.entry_norm_le
#print axioms ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.boundaryColumn_L2

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.critical_parameters, `ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.entry_eq_matrix, `ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.column_norm_sq, `ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.entry_norm_le, `ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110.boundaryColumn_L2]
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
  liftIO <| IO.FS.writeFile "f041_critical_column_norms_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_CRITICAL_COLUMN_NORMS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
