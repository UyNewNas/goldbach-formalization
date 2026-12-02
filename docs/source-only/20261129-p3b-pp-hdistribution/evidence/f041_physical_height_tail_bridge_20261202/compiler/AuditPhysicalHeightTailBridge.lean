import ImbalancedChen.Part3ActualHighStripNativeCylinderInverse
import Lean

#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_coe
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_continuous
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_pos
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.positiveHeight_Icc_isCompact
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderBand_isCompact
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderBand_measure_lt_top
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_realBand_measure_lt_top
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.positiveHeight_volume_univ
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightMeasure_ne_zero
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderMeasure_univ
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderMeasure_ne_zero
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.circleHaar_eq_volume
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.circle_integral_eq_Ico
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.height_integral_eq_weighted_volume
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_lintegral_norm_sq
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq_representatives
#print axioms ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq_weighted_representatives
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightDensity_eq_tailDensity
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightMeasure_map_positive
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightMeasure_open_one_map
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.positive_real_ae_eq_height
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.real_positive_volume_ae_eq_height
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.positive_real_ae_eq_closed_height_tail
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.continuous_positive_compact_height_memLp
#print axioms ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.native_closed_height_tail_to_physicalTail
#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.circle_projection_Ico_measurePreserving
#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStripCircleCoordinate_measurable
#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStrip_circle_map_measure
#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStripCircleCoordinate_measurePreserving
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.positiveHeight_map_coe_measure
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinderRealHeight_measurableEmbedding
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinder_real_height_map
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.closedCylinderTail_measurable
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinder_real_height_tail_map
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStripNativeCylinderCoordinate_measurable
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStrip_native_cylinder_map_measure
#print axioms ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStripNativeCylinderCoordinate_measurePreserving
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_measurable
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.coordinate_nativeCylinderPoint
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_coordinate
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_mem_highStrip
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_map_measure
#print axioms ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_measurePreserving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_coe,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_continuous,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightDensity_pos,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.positiveHeight_Icc_isCompact,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderBand_isCompact,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderBand_measure_lt_top,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_realBand_measure_lt_top,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.positiveHeight_volume_univ,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.heightMeasure_ne_zero,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderMeasure_univ,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinderMeasure_ne_zero,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.circleHaar_eq_volume,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.circle_integral_eq_Ico,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.height_integral_eq_weighted_volume,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_lintegral_norm_sq,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq_representatives,
    `ImbalancedChen.Part3.CuspCylinderMeasure20261024z.cylinder_integral_norm_sq_weighted_representatives,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightDensity_eq_tailDensity,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightMeasure_map_positive,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.heightMeasure_open_one_map,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.positive_real_ae_eq_height,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.real_positive_volume_ae_eq_height,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.positive_real_ae_eq_closed_height_tail,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.continuous_positive_compact_height_memLp,
    `ImbalancedChen.Part3.PhysicalHeightTailMeasureBridge20261026b.native_closed_height_tail_to_physicalTail,
    `ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.circle_projection_Ico_measurePreserving,
    `ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStripCircleCoordinate_measurable,
    `ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStrip_circle_map_measure,
    `ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStripCircleCoordinate_measurePreserving,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.positiveHeight_map_coe_measure,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinderRealHeight_measurableEmbedding,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinder_real_height_map,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.closedCylinderTail_measurable,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.cylinder_real_height_tail_map,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStripNativeCylinderCoordinate_measurable,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStrip_native_cylinder_map_measure,
    `ImbalancedChen.Part3.ActualHighStripNativeCylinderMeasure20261026b.highStripNativeCylinderCoordinate_measurePreserving,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_measurable,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.coordinate_nativeCylinderPoint,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_coordinate,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_mem_highStrip,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_map_measure,
    `ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b.nativeCylinderPoint_measurePreserving]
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_physical_height_tail_bridge_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_PHYSICAL_HEIGHT_TAIL_BRIDGE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
