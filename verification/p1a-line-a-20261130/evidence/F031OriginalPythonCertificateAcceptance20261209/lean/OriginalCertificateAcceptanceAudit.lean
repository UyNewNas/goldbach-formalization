import ImbalancedChen.P4AOriginalCompactCertificateConsumer
import Lean

#check ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.row_sound
#print axioms ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.row_sound
#check ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound
#print axioms ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound
#check ImbalancedChen.P4AOriginalCompactCertificateConsumer.fixed_remainder_integrals_le_certificate
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.fixed_remainder_integrals_le_certificate
#check ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate
#check ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalMixedUpper_lt_frozen_compact_upper
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalMixedUpper_lt_frozen_compact_upper
#check ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.row_sound,
    ``ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound,
    ``ImbalancedChen.P4AOriginalCompactCertificateConsumer.fixed_remainder_integrals_le_certificate,
    ``ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate,
    ``ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalMixedUpper_lt_frozen_compact_upper,
    ``ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper]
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
