import ImbalancedChen.Part3OriginalRegularGaussianWeights
import ImbalancedChen.Part3OriginalRegularGaussianMoment
import ImbalancedChen.Part3OriginalRegularPreKuznetsovFourier
import Lean

#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.gaussian_integrable
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.weight_integrable
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.major_integrable
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.major_scale
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.sine_major
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.sine_far_major
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.cosine_major
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.cosine_far_major
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.integral_price
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovFourier20261113.fourier_gaussian_weight
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovFourier20261113.full_gaussian_diagonal

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.gaussian_integrable, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.weight_integrable, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.major_integrable, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.major_scale, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.sine_major, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.sine_far_major, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.cosine_major, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.cosine_far_major, `ImbalancedChen.Part3.OriginalRegularGaussianMoment20261113.integral_price, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovFourier20261113.fourier_gaussian_weight, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovFourier20261113.full_gaussian_diagonal]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_gaussian_regular_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_GAUSSIAN_REGULAR_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
