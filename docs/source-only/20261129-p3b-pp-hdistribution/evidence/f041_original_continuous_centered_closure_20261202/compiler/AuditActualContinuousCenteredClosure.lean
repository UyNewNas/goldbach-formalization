import ImbalancedChen.Part3ActualContinuousCenteredClosure
import Lean

#print axioms ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112.centered_inner
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_closed
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.centeredSeed_mem
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_le
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_perp_iff

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112.centered_inner,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_closed,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.centeredSeed_mem,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_le,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.centered_perp_iff]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "actual_centered_closure_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"ACTUAL_CENTERED_CLOSURE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
