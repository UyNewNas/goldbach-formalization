import ImbalancedChen.Part3ActualInitialPrincipalAutomorphy
import Lean

#print axioms ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.exists_gamma0_degeneracy_matrix
#print axioms ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.scaled_function_gamma0_invariant
#print axioms ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.positiveBase_SL2_apply
#print axioms ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.complexSeed_SL2_apply
#print axioms ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.primitiveComplexEisenstein_SL2_invariant
#print axioms ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.primitiveComplexEisenstein_dilation_invariant

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.exists_gamma0_degeneracy_matrix,
    `ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly.scaled_function_gamma0_invariant,
    `ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.positiveBase_SL2_apply,
    `ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.complexSeed_SL2_apply,
    `ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.primitiveComplexEisenstein_SL2_invariant,
    `ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy.primitiveComplexEisenstein_dilation_invariant]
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
  liftIO <| IO.FS.writeFile "f041_initial_principal_automorphy_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_INITIAL_PRINCIPAL_AUTOMORPHY_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
