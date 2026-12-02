import ImbalancedChen.Part3ActualContinuousPhysicalComplement
import Lean

#print axioms ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.allFrameCuspSubspace
#print axioms ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.mem_allFrameCuspSubspace_iff
#print axioms ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.allFrameCuspSubspace_closed
#print axioms ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.frameZeroSeedL2_inner_eq_fourier
#print axioms ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.centered_perp_iff_centered_cusp
#print axioms ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_constant_projection
#print axioms ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_le_constant_perp
#print axioms ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_le_centered_perp
#print axioms ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.centered_eq_physical_complement

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.allFrameCuspSubspace,
    `ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.mem_allFrameCuspSubspace_iff,
    `ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.allFrameCuspSubspace_closed,
    `ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b.frameZeroSeedL2_inner_eq_fourier,
    `ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.centered_perp_iff_centered_cusp,
    `ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_constant_projection,
    `ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_le_constant_perp,
    `ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.cusp_le_centered_perp,
    `ImbalancedChen.Part3.ActualContinuousPhysicalComplement20261112.centered_eq_physical_complement]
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
  liftIO <| IO.FS.writeFile "actual_physical_complement_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"ACTUAL_PHYSICAL_COMPLEMENT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
