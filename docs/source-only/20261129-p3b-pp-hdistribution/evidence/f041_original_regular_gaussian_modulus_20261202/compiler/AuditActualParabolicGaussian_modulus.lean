import ImbalancedChen.Part3PoissonDecay
import ImbalancedChen.Part3OriginalRegularGaussianForms
import ImbalancedChen.Part3OriginalRegularGaussianSingleModulus
import ImbalancedChen.Part3OriginalRegularGaussianLongModulus
import ImbalancedChen.Part3OriginalRegularGaussianOffDiagonal
import Lean

#print axioms ImbalancedChen.Part3.CommonSmoothCutoff.poisson_decay_summable_nat
#print axioms ImbalancedChen.Part3.CommonSmoothCutoff.poisson_decay_tsum_nat_le
#print axioms ImbalancedChen.Part3.CommonSmoothCutoff.poissonNonzeroDecay_summable_tsum_le
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianForms20261113.numerator_forms
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianForms20261113.all_forms
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianSingleModulus20261113.short_modulus
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianLongModulus20261113.long_modulus
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianOffDiagonal20261113.full_progression
#print axioms ImbalancedChen.Part3.OriginalRegularGaussianOffDiagonal20261113.gaussian_off_diagonal

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.CommonSmoothCutoff.poisson_decay_summable_nat, `ImbalancedChen.Part3.CommonSmoothCutoff.poisson_decay_tsum_nat_le, `ImbalancedChen.Part3.CommonSmoothCutoff.poissonNonzeroDecay_summable_tsum_le, `ImbalancedChen.Part3.OriginalRegularGaussianForms20261113.numerator_forms, `ImbalancedChen.Part3.OriginalRegularGaussianForms20261113.all_forms, `ImbalancedChen.Part3.OriginalRegularGaussianSingleModulus20261113.short_modulus, `ImbalancedChen.Part3.OriginalRegularGaussianLongModulus20261113.long_modulus, `ImbalancedChen.Part3.OriginalRegularGaussianOffDiagonal20261113.full_progression, `ImbalancedChen.Part3.OriginalRegularGaussianOffDiagonal20261113.gaussian_off_diagonal]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_gaussian_modulus_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_GAUSSIAN_MODULUS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
