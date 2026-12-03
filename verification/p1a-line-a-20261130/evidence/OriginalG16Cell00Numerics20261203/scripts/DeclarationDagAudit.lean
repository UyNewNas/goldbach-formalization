import ImbalancedChen.P2OriginalSaving16Cell00Numerics
import Lean

open Lean Elab Command

/-! Audit the actual compiled cell00 source-binding, finite-row, and
exact floor-total declarations. Type and value edges remain separate.
This diagnostic adds no mathematical premise. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalSaving16Cell00Numerics.original_lu_checked,
    ``ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_simplex_operations,
    ``ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_q96_aggregate]
  let project := fun n : Name =>
    n.toString.startsWith "ImbalancedChen." ||
      n.toString.startsWith "_private.ImbalancedChen."
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut nodes : Array Json := #[]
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
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx]!
      | none => .anonymous
    for child in typeEdges ++ valueEdges do
      if project child && !seen.contains child then todo := todo.push child
    nodes := nodes.push <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("module", toJson moduleName.toString),
      ("type_edges", toJson (typeEdges.map Name.toString)),
      ("value_edges", toJson (valueEdges.map Name.toString))]
  let report := Json.mkObj [
    ("roots", toJson (roots.map Name.toString)),
    ("project_node_count", toJson nodes.size),
    ("nodes", Json.arr nodes),
    ("boundary", toJson "Non-project constants recorded, not expanded; pinned Lean/Mathlib and axiom audit retained.")]
  liftIO <| IO.FS.writeFile "/workspace/p1a-g16-cell00-20261203/evidence/declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"



#check ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_counts
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_counts

#check ImbalancedChen.P2OriginalSaving16Cell00Numerics.original_lu_checked
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Numerics.original_lu_checked

#check ImbalancedChen.P2OriginalSaving16Cell00Numerics.original_volume_binding
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Numerics.original_volume_binding

#check ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_simplex_operations
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_simplex_operations

#check ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_q96_aggregate
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Numerics.literal_q96_aggregate
