import Lean
import ImbalancedChen.P5OriginalWPhysicalAtomNormalization

/-!
Audit-only file for the three actual F086 physical fixed-atom declarations.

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

#print ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.rough_fine_word_squarefree_coefficient
#print axioms ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.rough_fine_word_squarefree_coefficient

#print ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.retained_whole_slots_eq_physical_atom
#print axioms ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.retained_whole_slots_eq_physical_atom

#print ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W
#print axioms ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for declName in [
      ``ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.rough_fine_word_squarefree_coefficient,
      ``ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.retained_whole_slots_eq_physical_atom,
      ``ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W] do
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
