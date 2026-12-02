import ImbalancedChen.Part3LogHorocycleLaplaceBoundary
import Lean

#print axioms ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly.integral_schwartz_fourier_mul
#print axioms ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly.fourier_toLp_ae_eq
#print axioms ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularFourierUnitary_toLp_ae
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.kernel
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.weight_l1
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_integrable
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_differentiable
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_pos
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_le
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_zero
#print axioms ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_fourier_boundary

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly.integral_schwartz_fourier_mul,
    `ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly.fourier_toLp_ae_eq,
    `ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularFourierUnitary_toLp_ae,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.kernel,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.weight_l1,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_integrable,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_differentiable,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_pos,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_le,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.step_zero,
    `ImbalancedChen.Part3.LogHorocycleLaplaceBoundary20261112.laplace_fourier_boundary]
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
  liftIO <| IO.FS.writeFile "f041_marked_laplace_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_MARKED_LAPLACE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
