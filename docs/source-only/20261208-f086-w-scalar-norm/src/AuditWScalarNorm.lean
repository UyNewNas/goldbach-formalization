import Lean
import ImbalancedChen.P5OriginalWScalarNorm

set_option pp.all true
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.OriginalWScalarNorm.exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm]
  let mut index := 0
  while index < declNames.size do
    let declName := declNames[index]!
    let some info := env.checked.get.find? declName
      | throwError "Missing checked declaration: {declName}"
    let some proof := info.value? (allowOpaque := true)
      | throwError "Missing proof value for checked declaration: {declName}"
    elabCommand (← `(command| #print $(mkIdent declName)))
    elabCommand (← `(command| #print axioms $(mkIdent declName)))
    logInfo m!"DIRECT_DEPENDENCIES_BEGIN|{declName}"
    for dep in info.type.getUsedConstants do
      logInfo m!"DIRECT_EDGE|type|{declName}|{dep}"
    for dep in proof.getUsedConstants do
      logInfo m!"DIRECT_EDGE|value|{declName}|{dep}"
      if dep.toString.startsWith "_private.ImbalancedChen.P5OriginalWScalarNorm." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1
  unless declNames.size == 7 do
    throwError "Expected one main declaration, five private helpers and one generated proof auxiliary, found {declNames.size}"
