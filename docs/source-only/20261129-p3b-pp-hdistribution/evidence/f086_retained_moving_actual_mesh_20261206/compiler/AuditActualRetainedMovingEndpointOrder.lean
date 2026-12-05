import ImbalancedChen.P3BActualRetainedMovingEndpointOrder

-- Inspect the actual coordinate definitions used at the archived source boundary.
set_option pp.proofs false in
#print ImbalancedChen.actualPrimeTupleLog
set_option pp.proofs false in
#print ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates
#print axioms ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates_strictAnti

set_option pp.proofs false in
#print ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs
#print axioms ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let name := ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs
  let some info := env.checked.get.find? name | throwError "Missing audited root {name}"
  let some value := info.value? (allowOpaque := true)
    | throwError "Audited root has no proof value: {name}"
  let project := value.getUsedConstants.filter fun n =>
    n.toString.startsWith "ImbalancedChen." || n.toString.startsWith "MathlibNt." ||
    n.toString.startsWith "_private.ImbalancedChen." || n.toString.startsWith "_private.MathlibNt."
  logInfo m!"DIRECT PROJECT PROOF DEPENDENCIES {project.toList}"

-- Inspect actual type/value references, independently of the source import graph.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let root := ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs
  let mut pending := #[root]
  let mut visited : Std.HashSet Name := ∅
  let mut unresolved : Array Name := #[]
  let mut project : Array Name := #[]
  let mut rawAxioms : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then
      continue
    visited := visited.insert name
    if name.toString.startsWith "ImbalancedChen." || name.toString.startsWith "MathlibNt." ||
        name.toString.startsWith "_private.ImbalancedChen." ||
        name.toString.startsWith "_private.MathlibNt." then
      project := project.push name
    match env.checked.get.find? name with
    | none => unresolved := unresolved.push name
    | some info =>
      pending := pending ++ info.type.getUsedConstants
      if let some value := info.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match info with
      | .axiomInfo _ => rawAxioms := rawAxioms.push name
      | .inductInfo value => pending := pending ++ value.ctors.toArray
      | _ => pure ()
  logInfo m!"TRANSITIVE TYPE/VALUE REFERENCES: {visited.size}; unresolved: {unresolved.toList}"
  logInfo m!"TRANSITIVE PROJECT REFERENCES: {project.toList}"
  logInfo m!"RAW KERNEL-ENV AXIOM REFERENCES: {(rawAxioms.qsort Name.lt).toList}"
  for name in #[
      ``ImbalancedChen.actualPrimeTupleLog,
      ``ImbalancedChen.firstExitNextSelectionCandidates,
      ``ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates_strictAnti,
      ``ImbalancedChen.P5Z.U1011OriginalSixteenNearCapBoxProfiles.rational_parameters,
      ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.retained_moving_W_common_mesh_inputs] do
    logInfo m!"REFERENCE {name}: {visited.contains name}"
  unless unresolved.isEmpty do
    throwError "Declaration-reference audit has unresolved constants"
