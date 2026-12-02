import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomTraceClass
import Lean

#print axioms ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_spatial_packet_budget
#print axioms ImbalancedChen.Part3.M001.f041B15_negativeAtom_trace_class
#print axioms ImbalancedChen.Part3.M001.f041B15_negativeAtom_trace_class_at_scale

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202.original_spatial_packet_budget,
    `ImbalancedChen.Part3.M001.f041B15_negativeAtom_trace_class,
    `ImbalancedChen.Part3.M001.f041B15_negativeAtom_trace_class_at_scale]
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
  liftIO <| IO.FS.writeFile "f041_b15_spatial_trace_class_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_B15_SPATIAL_TRACE_CLASS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
