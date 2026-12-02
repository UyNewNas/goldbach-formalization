import ImbalancedChen.Part3RealPowerSeedConstantMode
import Lean

#print axioms ImbalancedChen.Part3.PowerSeedGaussianLaplace.powerSeed_eq_normalized_laplace
#print axioms ImbalancedChen.Part3.PowerSeedGaussianLaplace.gaussian_integer_fourier_fiber
#print axioms ImbalancedChen.Part3.PowerSeedFourierLaplaceFubini.fourierLaplaceKernel_joint_integrable
#print axioms ImbalancedChen.Part3.PowerSeedFourierLaplaceFubini.powerSeed_fourier_eq_laplace
#print axioms ComplexOrderKBridgeSourceOnly.complexOrderK_real
#print axioms ImbalancedChen.Part3.RealOrderKPositiveLaplace.scaled_positive_laplace_integral
#print axioms ImbalancedChen.Part3.PowerSeedNonzeroFourierK.powerSeed_nonzero_fourier_actualK
#print axioms ImbalancedChen.Part3RealPowerSeedConstantMode.integral_powerSeed

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.PowerSeedGaussianLaplace.powerSeed_eq_normalized_laplace,
    `ImbalancedChen.Part3.PowerSeedGaussianLaplace.gaussian_integer_fourier_fiber,
    `ImbalancedChen.Part3.PowerSeedFourierLaplaceFubini.fourierLaplaceKernel_joint_integrable,
    `ImbalancedChen.Part3.PowerSeedFourierLaplaceFubini.powerSeed_fourier_eq_laplace,
    `ComplexOrderKBridgeSourceOnly.complexOrderK_real,
    `ImbalancedChen.Part3.RealOrderKPositiveLaplace.scaled_positive_laplace_integral,
    `ImbalancedChen.Part3.PowerSeedNonzeroFourierK.powerSeed_nonzero_fourier_actualK,
    `ImbalancedChen.Part3RealPowerSeedConstantMode.integral_powerSeed]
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
  liftIO <| IO.FS.writeFile "f041_actual_real_power_seed_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REAL_POWER_SEED_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
