import ImbalancedChen.Part3OriginalRegularBruhatProfile
import ImbalancedChen.Part3OriginalRegularPreKuznetsovAngle
import ImbalancedChen.Part3OriginalRegularPreKuznetsovPolar
import ImbalancedChen.Part3OriginalRegularPreKuznetsovOrbitL1
import ImbalancedChen.Part3OriginalRegularPreKuznetsovInduced
import ImbalancedChen.Part3OriginalRegularPreKuznetsovAverage
import ImbalancedChen.Part3OriginalRegularPreKuznetsovOscillation
import Lean

#print axioms ImbalancedChen.Part3.OriginalPositiveScalarGeometry20261112.plane
#print axioms ImbalancedChen.Part3.OriginalPositiveScalarGeometry20261112.induced
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovAngle20261113.angular_derivative
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovAngle20261113.angular_norm
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.polar_density
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.diagonal
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovOrbitL120261113.angle_mass_bound
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovOrbitL120261113.polar_integrable
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovInduced20261113.induced_exponential
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovInduced20261113.induced_boundary
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.averaged_orbit
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovOscillation20261113.sine_orbit
#print axioms ImbalancedChen.Part3.OriginalRegularPreKuznetsovOscillation20261113.cosine_orbit

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalPositiveScalarGeometry20261112.plane, `ImbalancedChen.Part3.OriginalPositiveScalarGeometry20261112.induced, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovAngle20261113.angular_derivative, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovAngle20261113.angular_norm, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.polar_density, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113.diagonal, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovOrbitL120261113.angle_mass_bound, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovOrbitL120261113.polar_integrable, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovInduced20261113.induced_exponential, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovInduced20261113.induced_boundary, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113.averaged_orbit, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovOscillation20261113.sine_orbit, `ImbalancedChen.Part3.OriginalRegularPreKuznetsovOscillation20261113.cosine_orbit]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_gaussian_orbit_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_GAUSSIAN_ORBIT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
