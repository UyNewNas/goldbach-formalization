import ImbalancedChen.Part3OriginalPrescribedAbelLift
import Lean

#print axioms ImbalancedChen.Part3.OriginalAbelGaussian.g_integrable
#print axioms ImbalancedChen.Part3.OriginalAbelGaussian.transform
#print axioms ImbalancedChen.Part3.OriginalAbelGaussian.coordinate_identity
#print axioms ImbalancedChen.Part3.OriginalAbelGaussian.scaled_density
#print axioms ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.logLift_jets
#print axioms ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.H_ab_below
#print axioms ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.H_ab_euler_jets

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalAbelGaussian.g_integrable,
    `ImbalancedChen.Part3.OriginalAbelGaussian.transform,
    `ImbalancedChen.Part3.OriginalAbelGaussian.coordinate_identity,
    `ImbalancedChen.Part3.OriginalAbelGaussian.scaled_density,
    `ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.logLift_jets,
    `ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.H_ab_below,
    `ImbalancedChen.Part3.OriginalPrescribedAbelLift20261112.H_ab_euler_jets]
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
  liftIO <| IO.FS.writeFile "f041_abel_lift_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ABEL_LIFT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
