import Lean
import ImbalancedChen.P5OriginalWPhysicalDyadic

set_option pp.all true
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly]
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
      if dep.toString.startsWith "_private.ImbalancedChen.P5OriginalWPhysicalDyadic." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1

#print ImbalancedChen.Part3.factorCarrier
#print ImbalancedChen.Part3.MediumAtom.signedError
#print ImbalancedChen.Part3.MediumAdmissible
