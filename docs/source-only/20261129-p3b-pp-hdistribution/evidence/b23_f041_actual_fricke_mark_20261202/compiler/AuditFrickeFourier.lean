import ImbalancedChen.P3BM001ActualSquareE2W4FrickeFourier
import Lean

open ImbalancedChen.Part3.M001
open ImbalancedChen.Part3.ActualFrickeCuspPhase20261025a

#check original_cuspOneScaling_eq_fricke
#check sigmaOne_fourierCoeff_fricke_phase
#check f041SignedCuspPhase_mul_sigmaOneFourierCoeff_eq_fricke

#print axioms original_cuspOneScaling_eq_fricke
#print axioms sigmaOne_fourierCoeff_fricke_phase
#print axioms f041SignedCuspPhase_mul_sigmaOneFourierCoeff_eq_fricke

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualFrickeCuspPhase20261025a.original_cuspOneScaling_eq_fricke,
    `ImbalancedChen.Part3.ActualFrickeCuspPhase20261025a.sigmaOne_fourierCoeff_fricke_phase,
    `ImbalancedChen.Part3.M001.f041SignedCuspPhase_mul_sigmaOneFourierCoeff_eq_fricke]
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
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Recursively includes declarations whose actual declaring module is ImbalancedChen. External constants remain boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "fricke_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"FRICKE_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
