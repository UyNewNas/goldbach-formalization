import ImbalancedChen.Part3ActualRealMaassFourierK
import Lean

#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.actualRealK_ne_zero
#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.actualRealIK_weightedWronskian_ne_zero
#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.tail_weightedWronskian_eq
#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_solution_eq_IK
#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_initial_value_unique
#print axioms ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_L2_solution_eq_K
#print axioms ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actualBesselMode_eq_realK
#print axioms ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actual_coefficient_eq_native_realK
#print axioms ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.native_realK_coefficient_eq_value
#print axioms ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actual_nonzero_coefficient_eq_realK
#print axioms ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.realMaassKCoefficient_eq_value_at

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.RealBesselTailKSelection20261026a.actualRealK_ne_zero,
    `ImbalancedChen.Part3.RealBesselTailKSelection20261026a.actualRealIK_weightedWronskian_ne_zero,
    `ImbalancedChen.Part3.RealBesselTailKSelection20261026a.tail_weightedWronskian_eq,
    `ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_solution_eq_IK,
    `ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_initial_value_unique,
    `ImbalancedChen.Part3.RealBesselTailKSelection20261026a.real_tail_L2_solution_eq_K,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actualBesselMode_eq_realK,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actual_coefficient_eq_native_realK,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.native_realK_coefficient_eq_value,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.actual_nonzero_coefficient_eq_realK,
    `ImbalancedChen.Part3.ActualRealMaassFourierK20261026a.realMaassKCoefficient_eq_value_at]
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_real_maass_classification_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REAL_MAASS_CLASSIFICATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
