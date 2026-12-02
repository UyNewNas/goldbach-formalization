import ImbalancedChen.Part3ActualCutPlaneKLaplaceConnection
import Lean

open Set MeasureTheory Complex
open ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b
open ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b

example (ν : ℂ)
    (horder : ν = 0 ∨ (0 < ν.re ∧ ν.re < 1) ∨ (ν.re = 0 ∧ ν.im ≠ 0))
    {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    cutPlaneKWithZero ν ((ε : ℂ) + I * (q : ℂ)) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) + I * (q : ℂ)) * (Real.cosh u : ℂ)) *
        Complex.cosh (ν * (u : ℂ)) := by
  rw [cutPlaneKWithZero_eq_actual horder (by simpa [Complex.mul_re] using hε),
    complexArgumentK_eq_integral]

example (ν : ℂ)
    (horder : ν = 0 ∨ (0 < ν.re ∧ ν.re < 1) ∨ (ν.re = 0 ∧ ν.im ≠ 0))
    {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    cutPlaneKWithZero ν ((ε : ℂ) - I * (q : ℂ)) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) - I * (q : ℂ)) * (Real.cosh u : ℂ)) *
        Complex.cosh (ν * (u : ℂ)) := by
  rw [cutPlaneKWithZero_eq_actual horder (by simpa [Complex.mul_re] using hε),
    complexArgumentK_eq_integral]

#print axioms ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a.dampedGammaDensity_integral
#print axioms ImbalancedChen.Part3.ComplexOrderKSmallArgument20261025a.complexOrderK_small_argument
#print axioms ImbalancedChen.Part3.RegularizedNegativeGamma20261025a.regularizedKernel_integral
#print axioms ImbalancedChen.Part3.ComplexOrderKSecondSmallArgument20261025a.complexOrderK_second_small_argument
#print axioms ImbalancedChen.Part3.ActualComplexKIBasis.actualI_pair_weightedWronskian_ne_zero
#print axioms ImbalancedChen.Part3.ActualComplexKIBasis.actualK_eq_generalI_basis
#print axioms ImbalancedChen.Part3.ActualComplexKIConnection.complexOrderK_eq_generalI_sub
#print axioms ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_eq_actual

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a.dampedGammaDensity_integral,
    `ImbalancedChen.Part3.ComplexOrderKSmallArgument20261025a.complexOrderK_small_argument,
    `ImbalancedChen.Part3.RegularizedNegativeGamma20261025a.regularizedKernel_integral,
    `ImbalancedChen.Part3.ComplexOrderKSecondSmallArgument20261025a.complexOrderK_second_small_argument,
    `ImbalancedChen.Part3.ActualComplexKIBasis.actualI_pair_weightedWronskian_ne_zero,
    `ImbalancedChen.Part3.ActualComplexKIBasis.actualK_eq_generalI_basis,
    `ImbalancedChen.Part3.ActualComplexKIConnection.complexOrderK_eq_generalI_sub,
    `ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_eq_actual]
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
  liftIO <| IO.FS.writeFile "actual_cut_plane_k_laplace_connection_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_CUT_PLANE_K_LAPLACE_CONNECTION_GRAPH_WRITTEN nodes={nodes.size}"
