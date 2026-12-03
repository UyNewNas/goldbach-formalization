import ImbalancedChen.P3BActualSingletonMedium
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_medium_eq_atom_sum
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_medium_nonmodulus_licences

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_medium_eq_atom_sum,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_medium_nonmodulus_licences]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualComplementaryBlockBank.complementaryBlockBank_card_le,
    `ImbalancedChen.P3BActualComplementaryBlockBank.owner_mem_complementaryBlockBank_of_owns,
    `ImbalancedChen.P3BActualMediumKernel.finiteProductSignedError_mediumProductMass,
    `ImbalancedChen.P3BActualMediumComplement.owns_mem_attachMediumOwner_betaCarrier,
    `ImbalancedChen.P3BActualMediumComplement.sum_ownedCoefficient_eq,
    `ImbalancedChen.P3BActualMediumComplement.attachMediumOwner_beta_norm_le,
    `ImbalancedChen.P3BActualMediumSlot.attachRole_actual_alpha_gates,
    `ImbalancedChen.P3BActualMediumAuxiliarySW.attachRole_alphaCarrier,
    `ImbalancedChen.P3BActualMediumAuxiliarySW.uniformAuxiliarySW_of_attached_roles,
    `ImbalancedChen.P3BActualNormalizedOccurrences.occurrenceFactors_prod_apply_eq_scalar_mul,
    `ImbalancedChen.P3BActualNormalizedOccurrences.normalizedOccurrenceFactor_dyadic_apply,
    `ImbalancedChen.P3BActualNormalizedOccurrences.normalizedOccurrenceFactors_nonzero_owned_word,
    `ImbalancedChen.P3BActualNormalizedOccurrences.norm_le_one_of_mem_normalizedOccurrenceFactors,
    `ImbalancedChen.P3BActualMellinConvolution.mellinTwist_mul,
    `ImbalancedChen.P3BActualHBSelectedOccurrence.blockCoefficient_eq_occurrenceProduct,
    `ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_product_window,
    `ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window,
    `ImbalancedChen.P5Z.ActualHBMediumBranchPartition.firstMedium_some,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonChartWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonChartRoughness,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonRetainedMass,
    `ImbalancedChen.Part3.originalDyadicWindow_support]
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
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_actual_singleton_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

