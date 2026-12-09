import ImbalancedChen.P4AOriginalCompactPrefix16Split
import Lean

#check ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10.originalRow14_numeric
#check ImbalancedChen.P4AOriginalCompactPrefix16Split.row14Integral_eq_fixed_dfs_slice
#check ImbalancedChen.P4AOriginalCompactPrefix16Split.prefix16Integral_eq_fixed_dfs_take16
#check ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_eq_prefix16_add_fixed_dfs_drop16
#check ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_le_prefix16_add_fixed_dfs_drop16

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10.originalRow14_numeric
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.row14Integral_eq_fixed_dfs_slice
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.prefix16Integral_eq_fixed_dfs_take16
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_eq_prefix16_add_fixed_dfs_drop16
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_le_prefix16_add_fixed_dfs_drop16
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.fixedRows_drop15_take1
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.fixedRows_take16
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.fixedRows_drop15_eq_row14_append_drop16
#print axioms ImbalancedChen.P4AOriginalCompactPrefix16Split.fixedRows_drop16_length

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10.originalRow14_numeric,
    ``ImbalancedChen.P4AOriginalCompactPrefix16Split.row14Integral_eq_fixed_dfs_slice,
    ``ImbalancedChen.P4AOriginalCompactPrefix16Split.prefix16Integral_eq_fixed_dfs_take16,
    ``ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_eq_prefix16_add_fixed_dfs_drop16,
    ``ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_le_prefix16_add_fixed_dfs_drop16]
  let project := fun n : Name =>
    n.toString.startsWith "ImbalancedChen." ||
      n.toString.startsWith "_private.ImbalancedChen." ||
      n.toString.startsWith "F031CheckedRows." || n.toString.startsWith "_private.Block"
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
    ("import_modules", toJson (env.header.moduleNames.map Name.toString)),
    ("nodes", Json.arr nodes),
    ("boundary", toJson "Non-project constants recorded, not expanded; pinned Lean/Mathlib and axiom audit retained.")]
  liftIO <| IO.FS.writeFile "declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"
