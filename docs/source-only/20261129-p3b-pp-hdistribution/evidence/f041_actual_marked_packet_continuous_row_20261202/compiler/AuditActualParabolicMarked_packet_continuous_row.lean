import ImbalancedChen.Part3ActualContinuousPacketSpectrum
import ImbalancedChen.Part3ActualRegularContinuousDensity
import Lean

#print axioms ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.common_orderProbe
#print axioms ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.common_radialProbe
#print axioms ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.spectrum_congr_ae
#print axioms ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.packet_spectrum
#print axioms ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113.printedLineTerm_eq_four
#print axioms ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113.printedLineTerm_band

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.common_orderProbe, `ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.common_radialProbe, `ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.spectrum_congr_ae, `ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.packet_spectrum, `ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113.printedLineTerm_eq_four, `ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113.printedLineTerm_band]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_marked_packet_continuous_row_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_MARKED_PACKET_CONTINUOUS_ROW_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
