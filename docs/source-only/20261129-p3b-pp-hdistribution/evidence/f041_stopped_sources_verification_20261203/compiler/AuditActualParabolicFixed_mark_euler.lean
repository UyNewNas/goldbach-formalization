import ImbalancedChen.Part3FixedMarkPrimeMoment
import ImbalancedChen.Part3FixedMarkEulerMajorant
import ImbalancedChen.Part3FixedMarkEulerSummability
import Lean

#print axioms ImbalancedChen.Part3.FixedMarkTail.plane_energy
#print axioms ImbalancedChen.Part3.FixedMarkTail.prime_physical_fourth_le
#print axioms ImbalancedChen.Part3.FixedMarkTail.physical_le_majorant
#print axioms ImbalancedChen.Part3.FixedMarkTail.physical_unit_le_majorant
#print axioms ImbalancedChen.Part3.FixedMarkTail.price_coprime
#print axioms ImbalancedChen.Part3.FixedMarkTail.price_prime
#print axioms ImbalancedChen.Part3.FixedMarkTail.price_higher
#print axioms ImbalancedChen.Part3.FixedMarkTail.summable_majorant_price
#print axioms ImbalancedChen.Part3.FixedMarkTail.physical_twisted_summable

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.FixedMarkTail.plane_energy, `ImbalancedChen.Part3.FixedMarkTail.prime_physical_fourth_le, `ImbalancedChen.Part3.FixedMarkTail.physical_le_majorant, `ImbalancedChen.Part3.FixedMarkTail.physical_unit_le_majorant, `ImbalancedChen.Part3.FixedMarkTail.price_coprime, `ImbalancedChen.Part3.FixedMarkTail.price_prime, `ImbalancedChen.Part3.FixedMarkTail.price_higher, `ImbalancedChen.Part3.FixedMarkTail.summable_majorant_price, `ImbalancedChen.Part3.FixedMarkTail.physical_twisted_summable]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_fixed_mark_euler_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_FIXED_MARK_EULER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
