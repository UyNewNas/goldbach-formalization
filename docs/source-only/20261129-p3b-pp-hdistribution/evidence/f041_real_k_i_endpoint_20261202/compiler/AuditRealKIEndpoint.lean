import ImbalancedChen.Part3RealOrderIGrowthExclusion
import Lean

#print axioms ComplexOrderKBridgeSourceOnly.complexOrderK_real
#print axioms ComplexOrderKBridgeSourceOnly.realOrderIntegrand_integrable
#print axioms ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.actualRealOrderK_pos
#print axioms ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_real_re_pos
#print axioms ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_real_im_zero
#print axioms ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_memLp_two_Ioi
#print axioms ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalICore_term_le
#print axioms ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalI_quadratic_lower_bound
#print axioms ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalI_norm_lower_bound
#print axioms ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.realILogMode_not_memLp_two_Ioi
#print axioms ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.real_IK_combination_L2_I_coefficient_zero

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ComplexOrderKBridgeSourceOnly.complexOrderK_real,
    `ComplexOrderKBridgeSourceOnly.realOrderIntegrand_integrable,
    `ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.actualRealOrderK_pos,
    `ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_real_re_pos,
    `ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_real_im_zero,
    `ImbalancedChen.Part3.GeneralKRightEndpoint20261025a.radialK_memLp_two_Ioi,
    `ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalICore_term_le,
    `ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalI_quadratic_lower_bound,
    `ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.generalI_norm_lower_bound,
    `ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.realILogMode_not_memLp_two_Ioi,
    `ImbalancedChen.Part3.RealOrderIGrowthExclusion20261026a.real_IK_combination_L2_I_coefficient_zero]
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
  liftIO <| IO.FS.writeFile "f041_real_k_i_endpoint_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REAL_K_I_ENDPOINT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
