import ImbalancedChen.Part3PrescribedProbeSpatialL2
import Lean

#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_isCompact
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_transporter_card
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_hits
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_probe_height
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_strip_support
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_scaled_probe_norm_le
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_strip_trace_bound
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribedProbeL2Constant_nonneg
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_prescribed_probe_L2_bound
#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_prescribed_probe_memLp

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_isCompact,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_transporter_card,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.probeRectangle_hits,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_probe_height,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_strip_support,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_scaled_probe_norm_le,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribed_strip_trace_bound,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.prescribedProbeL2Constant_nonneg,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_prescribed_probe_L2_bound,
    `ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_prescribed_probe_memLp]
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
  liftIO <| IO.FS.writeFile "f041_prescribed_probe_spatial_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_PRESCRIBED_PROBE_SPATIAL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
