import ImbalancedChen.Part3OriginalRegularExponentialCarrier
import ImbalancedChen.Part3OriginalRegularCompactSeedProfile
import ImbalancedChen.Part3OriginalRegularCutoffPlane
import Lean

#print axioms ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly.realOrderK_half_eq_gaussian_closedForm
#print axioms ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly.realOrderK_half_eq_rpow
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.compact_profile
#print axioms ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112.fromLog_exp
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.cutoff_limit
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.value_price
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.measurable_value

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly.realOrderK_half_eq_gaussian_closedForm, `ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly.realOrderK_half_eq_rpow, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.compact_profile, `ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112.fromLog_exp, `ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.cutoff_limit, `ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.value_price, `ImbalancedChen.Part3.OriginalRegularCutoffPlane20261113.measurable_value]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_gaussian_compact_seed_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_GAUSSIAN_COMPACT_SEED_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
