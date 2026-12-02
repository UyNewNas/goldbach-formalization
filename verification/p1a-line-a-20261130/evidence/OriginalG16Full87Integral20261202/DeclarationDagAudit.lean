import ImbalancedChen.P2OriginalSaving16Full87Integral
import Lean

open Lean Elab Command

/-! Read the actual compiled declaration bodies for the two original G16
integral identities. Project type and value edges are recorded separately.
Lean/Mathlib edges are recorded as pinned boundaries. This diagnostic command
adds no mathematical premise to the proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87,
    ``ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum]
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
  liftIO <| IO.FS.writeFile "/workspace/p1a-g16-integral-20261202/declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"

-- Actual consumer types and the original suppliers used by the two roots.
#check ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87
#check ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum
#check ImbalancedChen.P2OriginalSaving16Full87SourceBinding.atlasCell_bijective
#check ImbalancedChen.P2OriginalSaving16Full87SourceBinding.original_rows_exact
#check ImbalancedChen.P2OriginalSaving16Full87SourceBinding.sourceRows_iff_full87_source
#check ImbalancedChen.P2OriginalSaving16Full87SourceBinding.source_selected_and_cap
#check ImbalancedChen.P2OriginalSaving16CellOwnership.region_integral_eq_sum_cells

#print axioms ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87
#print axioms ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum
#print axioms ImbalancedChen.P2OriginalSaving16Full87SourceBinding.atlasCell_bijective
#print axioms ImbalancedChen.P2OriginalSaving16Full87SourceBinding.original_rows_exact
#print axioms ImbalancedChen.P2OriginalSaving16Full87SourceBinding.sourceRows_iff_full87_source
#print axioms ImbalancedChen.P2OriginalSaving16Full87SourceBinding.source_selected_and_cap
#print axioms ImbalancedChen.P2OriginalSaving16CellOwnership.region_integral_eq_sum_cells
