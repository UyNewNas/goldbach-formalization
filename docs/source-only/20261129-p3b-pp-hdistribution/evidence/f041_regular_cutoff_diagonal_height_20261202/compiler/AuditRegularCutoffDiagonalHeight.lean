import ImbalancedChen.Part3OriginalRegularCutoffDiagonalHeight
import Lean

#print axioms ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window
#print axioms ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window_bounds
#print axioms ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window_eventually
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.height
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density_integrable
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density_total
#print axioms ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.height_limit

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window, `ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window_bounds, `ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112.window_eventually, `ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density, `ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.height, `ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density_integrable, `ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.density_total, `ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113.height_limit]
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
  liftIO <| IO.FS.writeFile "f041_regular_cutoff_diagonal_height_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REGULAR_CUTOFF_DIAGONAL_HEIGHT_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
