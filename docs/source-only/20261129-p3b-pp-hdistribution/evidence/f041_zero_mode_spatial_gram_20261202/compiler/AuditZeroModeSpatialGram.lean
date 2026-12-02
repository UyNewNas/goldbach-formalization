import ImbalancedChen.Part3ActualZeroModeSpatialGram
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.ActualEisensteinReciprocalGrowth20261110.reciprocal_le_zeta
#print axioms ImbalancedChen.Part3.ActualEisensteinReciprocalGrowth20261110.relative_reciprocal_bound
#print axioms ImbalancedChen.Part3.ActualEisensteinOrdinaryGrowth20261110.gamma_inverse_strip
#print axioms ImbalancedChen.Part3.ActualEisensteinOrdinaryGrowth20261110.original_ordinary_factors
#print axioms ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.divisorFloor
#print axioms ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.divisorFloor_pos
#print axioms ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.det_lower
#print axioms ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.dilation_strip_bound
#print axioms ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.completed_principal_band
#print axioms ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.completed_character_band
#print axioms ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.ordinary_band
#print axioms ImbalancedChen.Part3.ActualNativeHorizontalGrowth20261112.entry_horizontal
#print axioms ImbalancedChen.Part3.ActualNativeHorizontalGrowth20261112.scalar_horizontal
#print axioms ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112.native_horizontal_edges_vanish
#print axioms ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112.spatial_gram
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.principalFactor

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualEisensteinReciprocalGrowth20261110.reciprocal_le_zeta,
    `ImbalancedChen.Part3.ActualEisensteinReciprocalGrowth20261110.relative_reciprocal_bound,
    `ImbalancedChen.Part3.ActualEisensteinOrdinaryGrowth20261110.gamma_inverse_strip,
    `ImbalancedChen.Part3.ActualEisensteinOrdinaryGrowth20261110.original_ordinary_factors,
    `ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.divisorFloor,
    `ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.divisorFloor_pos,
    `ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.det_lower,
    `ImbalancedChen.Part3.ActualYoungHorizontalInverse20261112.dilation_strip_bound,
    `ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.completed_principal_band,
    `ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.completed_character_band,
    `ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112.ordinary_band,
    `ImbalancedChen.Part3.ActualNativeHorizontalGrowth20261112.entry_horizontal,
    `ImbalancedChen.Part3.ActualNativeHorizontalGrowth20261112.scalar_horizontal,
    `ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112.native_horizontal_edges_vanish,
    `ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112.spatial_gram,
    `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.principalFactor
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
  liftIO <| IO.FS.writeFile "zero_mode_spatial_gram_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ZERO_MODE_SPATIAL_GRAM_GRAPH_WRITTEN nodes={nodes.size}"
