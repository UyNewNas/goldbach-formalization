import ImbalancedChen.Part3ActualImaginaryMaassFourierK
import Lean

#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.actual_imaginary_orderK_eventually_re_pos
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_eventually_ne_zero
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_nonzero_anchor
#print axioms ImbalancedChen.Part3.ImaginaryRadialCutoffEnergy20261026b.cutoff_terms_integrable
#print axioms ImbalancedChen.Part3.ImaginaryRadialCutoffEnergy20261026b.tail_cutoff_Caccioppoli
#print axioms ImbalancedChen.Part3.ImaginaryRadialInitialValueUniqueness20261026b.tail_initial_value_unique
#print axioms ImbalancedChen.Part3.ImaginaryRadialTailDerivativeL220261026b.derivative_memLp_two_smaller_tail
#print axioms ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_hasDerivAt_zero
#print axioms ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_eq
#print axioms ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_integrable
#print axioms ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.L2_tail_radialWronskian_eq_zero
#print axioms ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.L2_tail_initial_jets_dependent
#print axioms ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_hasDerivAt
#print axioms ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_second_hasDerivAt
#print axioms ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_tailSolution
#print axioms ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_ODE_and_L2_of_strip
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_second_hasDerivAt
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_tailSolution
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_memLp_two_positive
#print axioms ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.L2_tail_solution_eq_unique_actualK
#print axioms ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.actual_nonzero_coefficient_eq_unique_imaginaryK

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.actual_imaginary_orderK_eventually_re_pos,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_eventually_ne_zero,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_nonzero_anchor,
    `ImbalancedChen.Part3.ImaginaryRadialCutoffEnergy20261026b.cutoff_terms_integrable,
    `ImbalancedChen.Part3.ImaginaryRadialCutoffEnergy20261026b.tail_cutoff_Caccioppoli,
    `ImbalancedChen.Part3.ImaginaryRadialInitialValueUniqueness20261026b.tail_initial_value_unique,
    `ImbalancedChen.Part3.ImaginaryRadialTailDerivativeL220261026b.derivative_memLp_two_smaller_tail,
    `ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_hasDerivAt_zero,
    `ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_eq,
    `ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.radialWronskian_integrable,
    `ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.L2_tail_radialWronskian_eq_zero,
    `ImbalancedChen.Part3.ImaginaryRadialL2Wronskian20261026b.L2_tail_initial_jets_dependent,
    `ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_hasDerivAt,
    `ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_second_hasDerivAt,
    `ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_tailSolution,
    `ImbalancedChen.Part3.ActualImaginaryFourierLogODE20261026b.actualFourierLogMode_ODE_and_L2_of_strip,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_second_hasDerivAt,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_tailSolution,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.imaginaryK_memLp_two_positive,
    `ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b.L2_tail_solution_eq_unique_actualK,
    `ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.actual_nonzero_coefficient_eq_unique_imaginaryK]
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
  liftIO <| IO.FS.writeFile "f041_imaginary_maass_classification_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_IMAGINARY_MAASS_CLASSIFICATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
