import ImbalancedChen.Part3ActualNativeScatteringConstant
import ImbalancedChen.Part3ActualCriticalScatteringInitial
import ImbalancedChen.Part3ActualCriticalScatteringEntry
import ImbalancedChen.Part3ActualCriticalScatteringReciprocity
import ImbalancedChen.Part3ActualParabolicNonzeroRows
import Lean

#print axioms ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.positive_row_mean
#print axioms ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.horocycle_row_norms_summable
#print axioms ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.parabolic_constant_term
#print axioms ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.cuspFamily_initial_constant_term
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.continuedEntry_initial
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.continuedEntry_regularity
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.actual_constant_term
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.critical_native_constant_term
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.entries_symmetric
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.entry_conjugation
#print axioms ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.critical_entry_adjoint
#print axioms ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.geometricTerm_norm_summable
#print axioms ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.positive_row_fourier
#print axioms ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.parabolic_nonzero_fourier
#print axioms ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.native_initial_fourier

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.positive_row_mean, `ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.horocycle_row_norms_summable, `ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.parabolic_constant_term, `ImbalancedChen.Part3.ActualNativeScatteringConstant20261110.cuspFamily_initial_constant_term, `ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.continuedEntry_initial, `ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.continuedEntry_regularity, `ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.actual_constant_term, `ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110.critical_native_constant_term, `ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.entries_symmetric, `ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.entry_conjugation, `ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110.critical_entry_adjoint, `ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.geometricTerm_norm_summable, `ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.positive_row_fourier, `ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.parabolic_nonzero_fourier, `ImbalancedChen.Part3.ActualParabolicNonzeroRows20261123.native_initial_fourier]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_canonical_critical_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_CANONICAL_CRITICAL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
