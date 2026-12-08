import Lean
import ImbalancedChen.P5OriginalWAllRankMesh

/- Target audit; execution evidence is recorded separately. -/
set_option pp.all true
#print ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W
#print axioms ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for declName in [``ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W] do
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
