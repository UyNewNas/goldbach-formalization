import ImbalancedChen.Part3GeneralJBetaPoissonIntegral
import ImbalancedChen.Part3GeneralJSymmetricPoissonIntegral
import ImbalancedChen.Part3ActualJLocalOrderHolomorphic
import ImbalancedChen.Part3ActualJCriticalOrderZero
import ImbalancedChen.Part3ActualJCriticalLogBound
import ImbalancedChen.Part3OriginalPositiveMaassCentralTransform
import Lean

open Set Filter MeasureTheory
open scoped Topology
open ImbalancedChen.Part3.ActualGeneralJBesselSourceOnly (generalJ)
open ImbalancedChen.Part3.GeneralJSymmetricPoissonIntegralSourceOnly (generalJ_eq_symmetric_poisson_integral)

#print axioms ImbalancedChen.Part3.GeneralJBetaPoissonIntegralSourceOnly.jPoisson_moment_coefficient
#print axioms ImbalancedChen.Part3.GeneralJBetaPoissonIntegralSourceOnly.generalJ_eq_betaPoissonIntegral
#print axioms ImbalancedChen.Part3.GeneralJSymmetricPoissonIntegralSourceOnly.generalJ_eq_symmetric_poisson_integral
#print axioms ImbalancedChen.Part3.JBesselPoissonEvenMoments20261025a.poissonWeight_integrable
#print axioms ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a.orderPoissonIntegral_hasDerivAt
#print axioms ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a.generalJ_order_hasDerivAt
#print axioms ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJQuotient_eq
#print axioms ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJRealKernel_analyticAt_zero
#print axioms ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJRealKernel_zero
#print axioms ImbalancedChen.Part3.ActualJCriticalLogBound20261026a.exists_criticalJRealKernel_log_bound
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_eq_printed
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.orderDerivative_integrable
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_zero
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.printedPlus_tendsto_zero

example {q : ℝ} (hq : 0 < q) :
    generalJ 0 q = (((q / 2 : ℝ) : ℂ) ^ (0 : ℂ)) /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (0 + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) *
        (1 - (t : ℂ)^2)^((0 : ℂ) - 1 / 2) :=
  generalJ_eq_symmetric_poisson_integral (by norm_num) hq


open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a (actualJOrderDerivative)
open ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110 (printedPlus_tendsto_zero)

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun t : ℝ => (2*(Real.pi:ℂ)*Complex.I/(Real.sinh (Real.pi*t):ℂ)) *
      ∫ q in Ioi (0:ℝ), (generalJ (2*Complex.I*(t:ℂ)) q - generalJ (-(2*Complex.I*(t:ℂ))) q) *
        (spectralTest ell Y q/(q:ℂ))) (𝓝[≠] (0:ℝ))
      (𝓝 ((-8:ℂ) * ∫ q in Ioi (0:ℝ), actualJOrderDerivative 0 q * (spectralTest ell Y q/(q:ℂ)))) :=
  printedPlus_tendsto_zero ell hY

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.GeneralJBetaPoissonIntegralSourceOnly.jPoisson_moment_coefficient,
    `ImbalancedChen.Part3.GeneralJBetaPoissonIntegralSourceOnly.generalJ_eq_betaPoissonIntegral,
    `ImbalancedChen.Part3.GeneralJSymmetricPoissonIntegralSourceOnly.generalJ_eq_symmetric_poisson_integral,
    `ImbalancedChen.Part3.JBesselPoissonEvenMoments20261025a.poissonWeight_integrable,
    `ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a.orderPoissonIntegral_hasDerivAt,
    `ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a.generalJ_order_hasDerivAt,
    `ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJQuotient_eq,
    `ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJRealKernel_analyticAt_zero,
    `ImbalancedChen.Part3.ActualJCriticalOrderZero20261026a.criticalJRealKernel_zero,
    `ImbalancedChen.Part3.ActualJCriticalLogBound20261026a.exists_criticalJRealKernel_log_bound,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_eq_printed,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.orderDerivative_integrable,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_zero,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.printedPlus_tendsto_zero]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "original_positive_maass_central_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_MAASS_CENTRAL_GRAPH_WRITTEN nodes={nodes.size}"
