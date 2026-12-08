import Lean
import ImbalancedChen.P5UniqueHalfOpenDyadicFactors

set_option pp.all true
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declNames := #[``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.length, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.indices, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_one, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_nonzero, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.half_open, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.upper_boundary_zero, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_support, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.active_index_bound, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.active_length_le, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.reconstruct, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_unit, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_coprime, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.length_one_le, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.block_bank_card, ``ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.numeric_downward]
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
      if dep.toString.startsWith "_private.ImbalancedChen.P5UniqueHalfOpenDyadicFactors." &&
          !declNames.contains dep then
        declNames := declNames.push dep
    logInfo m!"DIRECT_DEPENDENCIES_END|{declName}"
    index := index + 1
