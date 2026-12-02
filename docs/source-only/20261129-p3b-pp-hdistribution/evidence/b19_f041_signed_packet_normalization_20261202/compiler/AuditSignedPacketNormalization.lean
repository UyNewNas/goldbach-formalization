import ImbalancedChen.P3BM001ActualSquareE2W4SignedPacketNormalization
import ImbalancedChen.P3BM001ActualSquareE2W4CuspFourier
import Lean

open ImbalancedChen.Part3.M001

#check f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
#check f041SignedCuspPhase_mul_actualOldFourierCoeff
#check f041ActualBeta_signedPacketNormalization
#check f041ActualCoprimePacketBeta_total_mass

#print axioms f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
#print axioms f041ActualBeta_signedPacketNormalization
#print axioms f041ActualCoprimePacketBeta_total_mass

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.M001.f041ActualBeta_signedPacketNormalization]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Recursively includes declarations whose actual declaring module is ImbalancedChen. External constants remain boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "signed_packet_normalization_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"SIGNED_PACKET_NORMALIZATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
