import Lean
import ImbalancedChen.P5OriginalWRetainedRoughSelector

/-!
Audit-only file for the four actual F086 retained-rough selector declarations.

API checked against pinned Lean commit
62eed1db4d67327ec8120be05f1a1b0847d74561:
* src/Lean/Declaration.lean: ConstantInfo.type and value? (allowOpaque := true).
* src/Lean/Util/CollectAxioms.lean: Expr.getUsedConstants and
  Environment.checked.get.find? (the checked kernel environment).

DIRECT_EDGE lines record immediate syntactic constant dependencies of the
type and proof separately.  They are not a transitive production DAG.
The separate #print axioms commands use Lean's transitive axiom audit.
No proof declaration is introduced or modified here.
-/

set_option pp.all true

#print ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest_actual_physical_product
#print axioms ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest_actual_physical_product

#print ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.canonicalSlots_whole_atom_product
#print axioms ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.canonicalSlots_whole_atom_product

#print ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.actual_outerSigma_mul_retainedRoughTest
#print axioms ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.actual_outerSigma_mul_retainedRoughTest

#print ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.W_whole_atom_retained_smooth_beta_regroup
#print axioms ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.W_whole_atom_retained_smooth_beta_regroup

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for declName in [
      ``ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest_actual_physical_product,
      ``ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.canonicalSlots_whole_atom_product,
      ``ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.actual_outerSigma_mul_retainedRoughTest,
      ``ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.W_whole_atom_retained_smooth_beta_regroup] do
    let some info := env.checked.get.find? declName
      | throwError "Missing checked declaration: {declName}"
    logInfo m!"DIRECT_DEPENDENCIES_BEGIN|{declName}"
    for dep in info.type.getUsedConstants do
      logInfo m!"DIRECT_EDGE|type|{declName}|{dep}"
    let some proof := info.value? (allowOpaque := true)
      | throwError "Missing proof value for checked declaration: {declName}"
    for dep in proof.getUsedConstants do
      logInfo m!"DIRECT_EDGE|value|{declName}|{dep}"
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
