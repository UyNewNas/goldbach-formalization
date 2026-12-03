import ImbalancedChen.Part3OriginalTwistedRectangle
import ImbalancedChen.Part3OriginalAllParameterKloosterman
import ImbalancedChen.Part3OriginalHolomorphicPhysicalCosine
import ImbalancedChen.Part3OriginalHolomorphicShortOscillation
import Lean

#print axioms ImbalancedChen.Part3.OriginalTwistedRectangle20261113.rectangular_twisted_bound
#print axioms ImbalancedChen.Part3.OriginalAllParameterKloosterman20261113.all_parameter_bound
#print axioms ImbalancedChen.Part3.OriginalAllParameterKloosterman20261113.twistedForm_conj
#print axioms ImbalancedChen.Part3.OriginalHolomorphicPhysicalCosine20261113.cosine_long_bound
#print axioms ImbalancedChen.Part3.OriginalHolomorphicPhysicalCosine20261113.cubic_row_energy
#print axioms ImbalancedChen.Part3.OriginalHolomorphicShortOscillation20261113.short_oscillation
#print axioms ImbalancedChen.Part3.OriginalHolomorphicShortOscillation20261113.root_row_product

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalTwistedRectangle20261113.rectangular_twisted_bound, `ImbalancedChen.Part3.OriginalAllParameterKloosterman20261113.all_parameter_bound, `ImbalancedChen.Part3.OriginalAllParameterKloosterman20261113.twistedForm_conj, `ImbalancedChen.Part3.OriginalHolomorphicPhysicalCosine20261113.cosine_long_bound, `ImbalancedChen.Part3.OriginalHolomorphicPhysicalCosine20261113.cubic_row_energy, `ImbalancedChen.Part3.OriginalHolomorphicShortOscillation20261113.short_oscillation, `ImbalancedChen.Part3.OriginalHolomorphicShortOscillation20261113.root_row_product]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_regular_oscillation_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_REGULAR_OSCILLATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
