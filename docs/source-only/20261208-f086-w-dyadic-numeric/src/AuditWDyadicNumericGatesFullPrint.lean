import Lean
import ImbalancedChen.P5OriginalWDyadicNumericGates

set_option pp.all true
set_option pp.proofs true
set_option pp.universes true
set_option pp.maxSteps 1000000
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.OriginalWDyadicNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_dyadic_numeric_gates]
  let mut index := 0
  while index < declNames.size do
    let declName := declNames[index]!
    let some info := env.checked.get.find? declName
      | throwError "Missing checked declaration: {declName}"
    let some proof := info.value? (allowOpaque := true)
      | throwError "Missing proof value for checked declaration: {declName}"
    logInfo m!"AUDIT_TYPE_BEGIN|{declName}"
    logInfo m!"{info.type}"
    logInfo m!"AUDIT_TYPE_END|{declName}"
    logInfo m!"AUDIT_VALUE_BEGIN|{declName}"
    logInfo m!"{proof}"
    logInfo m!"AUDIT_VALUE_END|{declName}"
    elabCommand (← `(command| #print axioms $(mkIdent declName)))
    logInfo m!"DIRECT_DEPENDENCIES_BEGIN|{declName}"
    for dep in info.type.getUsedConstants do
      logInfo m!"DIRECT_EDGE|type|{declName}|{dep}"
    for dep in proof.getUsedConstants do
      logInfo m!"DIRECT_EDGE|value|{declName}|{dep}"
      if dep.toString.startsWith "_private.ImbalancedChen.P5OriginalWDyadicNumericGates." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1

#check @ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.numeric_downward
#print ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.indices
#print ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.length
#print ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates
