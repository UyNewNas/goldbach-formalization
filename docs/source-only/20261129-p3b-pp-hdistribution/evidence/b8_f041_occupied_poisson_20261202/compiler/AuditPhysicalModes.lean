import ImbalancedChen.P3BM001ActualSquareE2W4PoissonZeroPhysical
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDyadic
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonTailPayment
import Lean

#print axioms ImbalancedChen.Part3.M001.f041ActualBeta_poissonTail_sq_le_occupied
#print axioms ImbalancedChen.Part3.M001.f041ActualBeta_zeroPoisson_sq_le_physical
#print axioms ImbalancedChen.Part3.M001.f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic
#print axioms ImbalancedChen.Part3.M001.f041_occupied_commonPoissonBlock_scale

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.M001.f041ActualBeta_poissonTail_sq_le_occupied,
    `ImbalancedChen.Part3.M001.f041ActualBeta_zeroPoisson_sq_le_physical,
    `ImbalancedChen.Part3.M001.f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic,
    `ImbalancedChen.Part3.M001.f041_occupied_commonPoissonBlock_scale]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n || n.toString.startsWith "_private.ImbalancedChen."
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
  liftIO <| IO.FS.writeFile "f041_physical_modes_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_PHYSICAL_MODES_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
