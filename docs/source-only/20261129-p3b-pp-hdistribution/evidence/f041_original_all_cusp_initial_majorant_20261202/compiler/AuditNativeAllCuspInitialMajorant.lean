import ImbalancedChen.Part3NativeAllCuspInitialQuotient
import Lean

#print axioms ImbalancedChen.Part3.RealEisensteinSeedConvergence.primitiveSeed_summable
#print axioms ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic.complexSeed_summable
#print axioms ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.nativeRow_norm_summable
#print axioms ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.norm_cuspEisenstein_vertical_le
#print axioms ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.allowedRow_height
#print axioms ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.cuspEisenstein_eq_normalizedRow_sum

#print axioms ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.initialQuotient_vertical_le

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.RealEisensteinSeedConvergence.primitiveSeed_summable,
    `ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic.complexSeed_summable,
    `ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.nativeRow_norm_summable,
    `ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.norm_cuspEisenstein_vertical_le,
    `ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.allowedRow_height,
    `ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.cuspEisenstein_eq_normalizedRow_sum,
    `ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.initialQuotient_vertical_le]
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
  liftIO <| IO.FS.writeFile "native_all_cusp_initial_majorant_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"NATIVE_ALL_CUSP_INITIAL_MAJORANT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
