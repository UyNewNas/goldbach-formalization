import ImbalancedChen.P2StageOneUpperBudget
import ImbalancedChen.P4AStageOneRetainedEighthDensity
import Lean

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2StageOneUpperBudget.upper_slack_F036_S1,
    ``ImbalancedChen.P2StageOneUpperBudget.original_retained_with_both_reserves_lt_upperCap,
    ``ImbalancedChen.P4AStageOneRetainedEighthDensity.retained_eighth_integrals_le_full87,
    ``ImbalancedChen.P4AStageOneRetainedEighthDensity.exists_original_fourth_retained_eighth_source_gain]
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
  liftIO <| IO.FS.writeFile "/workspace/p1a-s1-upper-20261202/declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"

#print axioms ImbalancedChen.P1Full87OriginalFourthTaggedDensity.exists_original_fourth_tagged_source_gain
#print axioms ImbalancedChen.P2StageOneUpperBudget.upper_slack_F036_S1
#print axioms ImbalancedChen.P2StageOneUpperBudget.original_retained_with_both_reserves_lt_upperCap
#print axioms ImbalancedChen.P4AStageOneRetainedEighthDensity.retained_eighth_integrals_le_full87
#print axioms ImbalancedChen.P4AStageOneRetainedEighthDensity.exists_original_fourth_retained_eighth_source_gain
