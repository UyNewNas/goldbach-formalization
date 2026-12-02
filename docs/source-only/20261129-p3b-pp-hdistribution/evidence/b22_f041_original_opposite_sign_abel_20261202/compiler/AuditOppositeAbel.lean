import ImbalancedChen.Part3OriginalPrescribedAbelProfile
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp
import Lean

open ImbalancedChen.Part3

#check M001.f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
#check OriginalAbelKernel.invert
#check OriginalPrescribedAbelProfile.inverse_exact
#check OriginalPrescribedAbelProfile.f_jet_below
#check OriginalPrescribedAbelProfile.f_jet_decay

#print axioms OriginalAbelKernel.invert
#print axioms OriginalPrescribedAbelProfile.inverse_exact
#print axioms OriginalPrescribedAbelProfile.f_jet_below
#print axioms OriginalPrescribedAbelProfile.f_jet_decay

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalAbelKernel.invert,
    `ImbalancedChen.Part3.OriginalPrescribedAbelProfile.inverse_exact,
    `ImbalancedChen.Part3.OriginalPrescribedAbelProfile.f_jet_below,
    `ImbalancedChen.Part3.OriginalPrescribedAbelProfile.f_jet_decay]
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
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "opposite_abel_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"OPPOSITE_ABEL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
