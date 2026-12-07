import Lean
import ImbalancedChen.P5OriginalWUniformRankMesh

/- Prepared audit only. No execution or PASS is claimed by this file. -/
set_option pp.all true
#print ImbalancedChen.P5Z.OriginalWUniformRankMesh.selected_W_row_retained_rank_le
#print axioms ImbalancedChen.P5Z.OriginalWUniformRankMesh.selected_W_row_retained_rank_le
#print ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget
#print axioms ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget
#print ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W
#print axioms ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for declName in [
      ``ImbalancedChen.P5Z.OriginalWUniformRankMesh.selected_W_row_retained_rank_le,
      ``ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget,
      ``ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W] do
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
