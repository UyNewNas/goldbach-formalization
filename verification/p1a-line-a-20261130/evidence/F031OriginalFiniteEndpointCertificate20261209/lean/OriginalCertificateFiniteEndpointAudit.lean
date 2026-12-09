import ImbalancedChen.P4AOriginalCertificateFiniteEndpoint
import Lean

#check ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.original_root_add_ideal_le_original_positive_sum
#print axioms ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.original_root_add_ideal_le_original_positive_sum
#check ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint
#print axioms ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint
#check ImbalancedChen.P4AOrdinaryRootFirstIntegral20261024zSourceOnly.originalOrdinaryRoot_eq_constant_add_originalFirstIntegral
#print axioms ImbalancedChen.P4AOrdinaryRootFirstIntegral20261024zSourceOnly.originalOrdinaryRoot_eq_constant_add_originalFirstIntegral
#check ImbalancedChen.actualExtendedThirdFiniteFunctional_uniform_approx
#print axioms ImbalancedChen.actualExtendedThirdFiniteFunctional_uniform_approx
#check ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum
#print axioms ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum

open Lean Elab Command

/-! Read the actual compiled declaration bodies. Project type and proof edges
are recorded separately. Lean/Mathlib edges are recorded as pinned boundaries.
This diagnostic command adds no mathematical premise to either proof module. -/
run_cmd do
  let env ← getEnv
  let roots := #[
    ``ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.original_root_add_ideal_le_original_positive_sum,
    ``ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint,
    ``ImbalancedChen.P4AOrdinaryRootFirstIntegral20261024zSourceOnly.originalOrdinaryRoot_eq_constant_add_originalFirstIntegral,
    ``ImbalancedChen.actualExtendedThirdFiniteFunctional_uniform_approx,
    ``ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum]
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
