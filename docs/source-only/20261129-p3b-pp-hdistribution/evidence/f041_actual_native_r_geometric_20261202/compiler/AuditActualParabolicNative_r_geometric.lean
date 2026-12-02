import ImbalancedChen.Part3ActualIncomingFourierSection
import ImbalancedChen.Part3ActualContinuousCharacterSlots
import ImbalancedChen.Part3ActualOrdinaryContinuousModes
import ImbalancedChen.Part3ActualContinuousClassFourier
import ImbalancedChen.Part3ActualNativeRGeometric
import ImbalancedChen.Part3ActualNativeRPacketDensity
import Lean

#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.sectionMode_cuspOne
#print axioms ImbalancedChen.Part3.ActualYoungCriticalProjection20261110.channel_slot
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.legal
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.original_expansion
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_fricke
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_infinity_mode
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_mode
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.channel_mode
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.native_mode
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.native_sigmaOne
#print axioms ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.critical_physical_mode
#print axioms ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_eq_geometric
#print axioms ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_packet_density
#print axioms ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_packet_band

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.sectionMode_cuspOne, `ImbalancedChen.Part3.ActualYoungCriticalProjection20261110.channel_slot, `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.legal, `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.original_expansion, `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_fricke, `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_infinity_mode, `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_mode, `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.channel_mode, `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.native_mode, `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.native_sigmaOne, `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.critical_physical_mode, `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_eq_geometric, `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_packet_density, `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_packet_band]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_native_r_geometric_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_NATIVE_R_GEOMETRIC_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
