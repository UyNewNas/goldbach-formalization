import ImbalancedChen.Part3ActualCuspOneGeometricPairing
import Lean

#print axioms ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.physicalFrameSeed
#print axioms ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110.original_eq_framed
#print axioms ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.one_zero_vector_ae
#print axioms ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.one_zero_pair
#print axioms ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.sourceOrbit
#print axioms ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.signed_geometric_pair

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.physicalFrameSeed,
    `ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110.original_eq_framed,
    `ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.one_zero_vector_ae,
    `ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.one_zero_pair,
    `ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.sourceOrbit,
    `ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112.signed_geometric_pair]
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
  liftIO <| IO.FS.writeFile "cusp_one_orientation_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"CUSP_ONE_ORIENTATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
