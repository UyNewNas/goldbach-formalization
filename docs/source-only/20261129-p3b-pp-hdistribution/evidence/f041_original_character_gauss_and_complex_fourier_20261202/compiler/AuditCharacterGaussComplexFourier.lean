import ImbalancedChen.Part3ActualCharacterGaussRows
import ImbalancedChen.Part3NativeCuspComplexPeriodization
import Lean

#print axioms ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.gauss_ne_zero
#print axioms ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.phase_sum
#print axioms ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_analyticOnNhd
#print axioms ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_ofReal
#print axioms ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_nonzero
#print axioms ImbalancedChen.Part3.NativeCuspComplexPeriodization20261027.shifted_periodizedComplexPowerSeed_nonzero

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.gauss_ne_zero,
    `ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.phase_sum,
    `ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_analyticOnNhd,
    `ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_ofReal,
    `ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027.actualPowerFourier_nonzero,
    `ImbalancedChen.Part3.NativeCuspComplexPeriodization20261027.shifted_periodizedComplexPowerSeed_nonzero]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "character_gauss_complex_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"CHARACTER_GAUSS_COMPLEX_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
