import ImbalancedChen.Part3PrescribedNegativeKExchange
import Lean

#print axioms ComplexOrderKBridgeSourceOnly.k_measurable
#print axioms ComplexOrderKBridgeSourceOnly.norm_complexOrderK_le_exp_neg_half
#print axioms ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transform_mass
#print axioms ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transform_reconstruction

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ComplexOrderKBridgeSourceOnly.k_measurable,
    `ComplexOrderKBridgeSourceOnly.norm_complexOrderK_le_exp_neg_half,
    `ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transform_mass,
    `ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transform_reconstruction]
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
  liftIO <| IO.FS.writeFile "f041_negative_k_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NEGATIVE_K_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
