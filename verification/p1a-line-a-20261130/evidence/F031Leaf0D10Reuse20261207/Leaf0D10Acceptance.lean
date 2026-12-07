import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10
import LeafPilot
import Lean

open Set MeasureTheory
open ImbalancedChen.P2OriginalCompactPrimitive2DSoundness
open ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
open ImbalancedChen.OriginalThirdCompactPartitionSourceOnly

example : ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail.leaf0 = _root_.leaf0 := rfl
example : ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail.pieces0 = _root_.pieces0 := rfl
example :
    (∫ t in leafRegion _root_.leaf0, compactKernel t) ≤ q80 16125661723914382 :=
  ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric
#print axioms ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric]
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
    ("nodes", Json.arr nodes),
    ("boundary", toJson "Non-project constants recorded, not expanded; pinned Lean/Mathlib and axiom audit retained.")]
  liftIO <| IO.FS.writeFile "declaration-dag.json"
    (report.compress ++ "\n")
  logInfo m!"DECLARATION_DAG_WRITTEN project_nodes={nodes.size} roots={roots.size}"

