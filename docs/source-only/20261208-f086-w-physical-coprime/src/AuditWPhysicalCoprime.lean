import Lean
import ImbalancedChen.P5OriginalWPhysicalCoprime

set_option pp.all true
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.OriginalWPhysicalCoprime.actual_W_atom_coefficient_coprime_target]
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
      if dep.toString.startsWith "_private.ImbalancedChen.P5OriginalWPhysicalCoprime." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1
