import Lean
import ImbalancedChen.P5OriginalWMeshNumericGates

set_option pp.all true
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.OriginalWMeshNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates]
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
      if dep.toString.startsWith "_private.ImbalancedChen.P5OriginalWMeshNumericGates." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1

#check @ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
#check @ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.exists_original15_medium_numeric_threshold
#print ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates
