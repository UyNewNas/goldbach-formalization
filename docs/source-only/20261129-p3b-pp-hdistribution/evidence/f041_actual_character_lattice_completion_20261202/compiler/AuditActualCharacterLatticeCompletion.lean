import ImbalancedChen.Part3ActualCharacterLatticeCompletion
import ImbalancedChen.Part3ActualCharacterInitialOldform
import Lean

#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeBase_pos
#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.norm_latticeSeed
#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_norm_summable
#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_zero_first
#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_zero_row
#print axioms ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeG_eq_LFunction_mul
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterEisenstein_gamma0_invariant
#print axioms ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s.characterLatticeOldform_invariant

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeBase_pos,
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.norm_latticeSeed,
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_norm_summable,
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_zero_first,
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeTerm_zero_row,
    `ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110.latticeG_eq_LFunction_mul,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterEisenstein_gamma0_invariant,
    `ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s.characterLatticeOldform_invariant]
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_actual_character_lattice_completion_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ACTUAL_CHARACTER_LATTICE_COMPLETION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
