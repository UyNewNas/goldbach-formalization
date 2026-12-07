import Lean
import ImbalancedChen.P5OriginalPresievedOuterSmoothRow

/-!
Audit-only file for the two actual F086 outer-row declarations.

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

#print ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth
#print axioms ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth

#print ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth_fibres
#print axioms ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth_fibres

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for declName in [
      ``ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth,
      ``ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow.actual_outerSigma_eq_rank_beta_smooth_fibres] do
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
