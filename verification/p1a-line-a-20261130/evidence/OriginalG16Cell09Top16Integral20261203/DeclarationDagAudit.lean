import ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral
import Lean

open Lean Elab Command

/-! Follow project declarations by their defining module, including the
Certificates namespace inside ImbalancedChen source files. Type and value
edges are retained separately. Imports alone are not counted as use. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalSaving16Cell09Top16Integral.original_vertex_mem_closure,
    ``ImbalancedChen.P2OriginalSaving16Cell09Top16Integral.original_row_q96,
    ``ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.original_within_cell_null_overlap,
    ``ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.selected_floor_le_cell_integral,
    ``ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.selected_floor_le_source_integral]
  let moduleOf := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx]!
    | none => .anonymous
  let project := fun n : Name =>
    (moduleOf n).toString.startsWith "ImbalancedChen." ||
      (moduleOf n).toString.startsWith "Certificates."
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut nodes : Array Json := #[]
  let mut external : NameSet := {}
  let mut externals : Array Json := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing compiled declaration: {name}"
    let typeEdges := info.type.getUsedConstants
    let (kind, valueEdges) := match info with
      | .thmInfo v => ("theorem", v.value.getUsedConstants)
      | .defnInfo v => ("definition", v.value.getUsedConstants)
      | .opaqueInfo v => ("opaque", v.value.getUsedConstants)
      | .axiomInfo _ => ("axiom", #[])
      | .ctorInfo _ => ("constructor", #[])
      | .inductInfo _ => ("inductive", #[])
      | .recInfo _ => ("recursor", #[])
      | .quotInfo _ => ("quotient", #[])
    for child in typeEdges ++ valueEdges do
      if project child then
        if !seen.contains child then todo := todo.push child
      else if !external.contains child then
        external := external.insert child
        externals := externals.push <| Json.mkObj [
          ("name", toJson child.toString),
          ("module", toJson (moduleOf child).toString)]
    nodes := nodes.push <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("module", toJson (moduleOf name).toString),
      ("type_edges", toJson (typeEdges.map Name.toString)),
      ("value_edges", toJson (valueEdges.map Name.toString))]
  let report := Json.mkObj [
    ("roots", toJson (roots.map Name.toString)),
    ("project_node_count", toJson nodes.size),
    ("nodes", Json.arr nodes), ("external_constants", Json.arr externals),
    ("project_rule", toJson "Defining module begins ImbalancedChen. or Certificates.; independent of declaration namespace."),
    ("boundary", toJson "Other constants recorded with origin module; pinned Lean/Mathlib and transitive axiom reports retained.")]
  liftIO <| IO.FS.writeFile
    "/workspace/p1a-g16-top16-20261203/evidence/declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"

#print axioms ImbalancedChen.P2OriginalSaving16Cell09Top16Integral.original_vertex_mem_closure
#print axioms ImbalancedChen.P2OriginalSaving16Cell09Top16Integral.original_row_q96
#print axioms ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.original_within_cell_null_overlap
#print axioms ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.selected_floor_le_cell_integral
#print axioms ImbalancedChen.P2OriginalSaving16Cell09Top16OwnedIntegral.selected_floor_le_source_integral
