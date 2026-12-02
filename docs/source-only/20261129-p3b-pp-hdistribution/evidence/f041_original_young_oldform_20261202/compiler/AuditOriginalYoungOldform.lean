import ImbalancedChen.Part3CharacterEisensteinRowAction
import ImbalancedChen.Part3CharacterEisensteinSeries
import ImbalancedChen.Part3ActualCharacterCuspRowReduction
import ImbalancedChen.Part3ActualCharacterCuspExpansion
import ImbalancedChen.Part3ActualYoungCuspCoefficients
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.degeneracyDiagonal_smul_coe
#print axioms ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight
#print axioms ImbalancedChen.Part3.CharacterEisensteinRowAction.primitiveWeight
#print axioms ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_norm_le_one
#print axioms ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_neg
#print axioms ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_vecMul
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint_coe
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint_im
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.scaled_positiveBase
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterEisenstein
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_literal
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_norm_le
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_norm_summable
#print axioms ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_summable
#print axioms ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s.characterLatticeOldform
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.scaleRow
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.content
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.content_pos
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.reduced
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.recover
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.dilationEquiv
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backContent
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backPair
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backPair_coordinates
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backContent_eq_gcd
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowScale
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowWeight
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_summand
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_row_expansion
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_row_summable
#print axioms ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowWeight_invariant
#print axioms ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.cuspCoefficient
#print axioms ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.cuspCoefficient_explicit
#print axioms ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.actual_oldform_eq_finite_cusp_sum
#print axioms ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.actual_oldform_eq_native_cusps
#print axioms ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.levelFactor
#print axioms ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.youngFrame_width
#print axioms ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.coefficient_at_youngFrame
#print axioms ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.kernel_conductor_support
#print axioms ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.original_oldform_eq_D_sum

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.degeneracyDiagonal_smul_coe,
    `ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight,
    `ImbalancedChen.Part3.CharacterEisensteinRowAction.primitiveWeight,
    `ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_norm_le_one,
    `ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_neg,
    `ImbalancedChen.Part3.CharacterEisensteinRowAction.characterWeight_vecMul,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint_coe,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.scaledPoint_im,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.scaled_positiveBase,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterEisenstein,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_literal,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_norm_le,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_norm_summable,
    `ImbalancedChen.Part3.CharacterEisensteinSeries.characterSeed_summable,
    `ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s.characterLatticeOldform,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.scaleRow,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.content,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.content_pos,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.reduced,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.recover,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.dilationEquiv,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backContent,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backPair,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backPair_coordinates,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.backContent_eq_gcd,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowScale,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowWeight,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_summand,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_row_expansion,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.original_row_summable,
    `ImbalancedChen.Part3.ActualCharacterCuspRowReduction20261110.rowWeight_invariant,
    `ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.cuspCoefficient,
    `ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.cuspCoefficient_explicit,
    `ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.actual_oldform_eq_finite_cusp_sum,
    `ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110.actual_oldform_eq_native_cusps,
    `ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.levelFactor,
    `ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.youngFrame_width,
    `ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.coefficient_at_youngFrame,
    `ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.kernel_conductor_support,
    `ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110.original_oldform_eq_D_sum
  ]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "original_young_oldform_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_YOUNG_OLDFORM_GRAPH_WRITTEN nodes={nodes.size}"
