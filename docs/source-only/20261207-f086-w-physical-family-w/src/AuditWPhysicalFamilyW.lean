import Lean
import ImbalancedChen.P5OriginalWPhysicalAtomFamilyW

/- Immediate checked type/proof-value edges and transitive axiom report.
No proof declaration or production transitive DAG is introduced here. -/
set_option pp.all true
#print ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W
#print axioms ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let declName := ``ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W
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
