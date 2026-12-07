import ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot
import ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine
import Lean

open ImbalancedChen.P2OriginalCompactPrimitive2DSoundness

-- The original computational API remains definitionally the original algorithm.
example (s t a : ℚ) :
    ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.sortedIntegral s t a =
      (if t ≤ 2 then (0,0) else
        (max 0 ⌊(((ImbalancedChen.P2OriginalCompactPrimitive2DQuery.query t).1 -
          (ImbalancedChen.P2OriginalCompactPrimitive2DQuery.query s).2 : ℤ):ℚ)/a⌋,
         max 0 ⌈(((ImbalancedChen.P2OriginalCompactPrimitive2DQuery.query t).2 -
          (ImbalancedChen.P2OriginalCompactPrimitive2DQuery.query s).1 : ℤ):ℚ)/a⌉)) := rfl

example (A C l h : ℚ) :
    ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.integral A C l h =
      (if l = h then (0,0)
       else if A = 0 then
         (⌊(h-l)*((ImbalancedChen.P2OriginalCompactPrimitive2DQuery.fastPoint C).lo:ℚ)⌋,
          ⌈(h-l)*((ImbalancedChen.P2OriginalCompactPrimitive2DQuery.fastPoint C).hi:ℚ)⌉)
       else if A < 0 then
         ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.sortedIntegral
           (A*h+C) (A*l+C) (-A)
       else
         ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.sortedIntegral
           (A*l+C) (A*h+C) A) := rfl

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048.query_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot.pilot128_primitive
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine.original_reciprocal_inner_query_bounds

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048.query_sound,
    ``ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot.pilot128_primitive,
    ``ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine.original_reciprocal_inner_query_bounds]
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

