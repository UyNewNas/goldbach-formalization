import ImbalancedChen.Part3ComplexOrderKQCalculus
import ImbalancedChen.Part3ComplexOrderKQODE
import ImbalancedChen.Part3GeneralIQODE
import ImbalancedChen.Part3ComplexBesselAbelBasis
import ImbalancedChen.Part3ActualKIBesselSolutions
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_zero
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.cosh_le_exp_abs_mul
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_norm_le
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_integrable
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_hasDerivAt
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_hasDerivAt
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_continuousOn
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.complexOrderK_hasDerivAt_q
#print axioms ImbalancedChen.Part3.ComplexOrderKQCalculus.deriv_complexOrderK_hasDerivAt_q
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFlux
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_hasDerivAt
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_integrable
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative_integrable
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_tendsto_zero
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative_integral_zero
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.complexOrderK_qMoment_ODE
#print axioms ImbalancedChen.Part3.ComplexOrderKQODE.complexOrderK_modifiedBessel_equation
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalIFirst
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalISecond
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_hasDerivAt
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalIFirst_hasDerivAt
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.deriv_generalI_hasDerivAt
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_differentiableAt
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_deriv_differentiableAt
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalISecond_continuousOn
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_contDiffOn_two
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_jet_equation
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_modifiedBessel_equation
#print axioms ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_normalized_first
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.PositiveBesselSolution
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian_hasDerivAt_zero
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian_eq
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.solution_eq_basis_at_one
#print axioms ImbalancedChen.Part3.ComplexBesselAbelBasis.exists_unique_basis_coefficients
#print axioms ImbalancedChen.Part3.ActualComplexKIBasis.actualK_positiveBesselSolution
#print axioms ImbalancedChen.Part3.ActualComplexKIBasis.actualI_positiveBesselSolution

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_zero,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.cosh_le_exp_abs_mul,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_norm_le,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_integrable,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMomentIntegrand_hasDerivAt,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_hasDerivAt,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.qMoment_continuousOn,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.complexOrderK_hasDerivAt_q,
    `ImbalancedChen.Part3.ComplexOrderKQCalculus.deriv_complexOrderK_hasDerivAt_q,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFlux,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_hasDerivAt,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_integrable,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative_integrable,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFlux_tendsto_zero,
    `ImbalancedChen.Part3.ComplexOrderKQODE.qFluxDerivative_integral_zero,
    `ImbalancedChen.Part3.ComplexOrderKQODE.complexOrderK_qMoment_ODE,
    `ImbalancedChen.Part3.ComplexOrderKQODE.complexOrderK_modifiedBessel_equation,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalIFirst,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalISecond,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_hasDerivAt,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalIFirst_hasDerivAt,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.deriv_generalI_hasDerivAt,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_differentiableAt,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_deriv_differentiableAt,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalISecond_continuousOn,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_contDiffOn_two,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_jet_equation,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_modifiedBessel_equation,
    `ImbalancedChen.Part3.GeneralIQODE20261025a.generalI_normalized_first,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.PositiveBesselSolution,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian_hasDerivAt_zero,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.weightedWronskian_eq,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.solution_eq_basis_at_one,
    `ImbalancedChen.Part3.ComplexBesselAbelBasis.exists_unique_basis_coefficients,
    `ImbalancedChen.Part3.ActualComplexKIBasis.actualK_positiveBesselSolution,
    `ImbalancedChen.Part3.ActualComplexKIBasis.actualI_positiveBesselSolution
  ]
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
  liftIO <| IO.FS.writeFile "original_ki_ode_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_KI_ODE_GRAPH_WRITTEN nodes={nodes.size}"
