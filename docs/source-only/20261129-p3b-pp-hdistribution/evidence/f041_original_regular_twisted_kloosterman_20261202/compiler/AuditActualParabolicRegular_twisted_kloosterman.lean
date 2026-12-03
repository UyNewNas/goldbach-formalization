import ImbalancedChen.Part3OriginalDiscreteFirstDerivative
import ImbalancedChen.Part3IntervalHarmonicPairBound
import ImbalancedChen.Part3OriginalKloostermanFiniteGram
import ImbalancedChen.Part3OriginalTwistedSqrtIncrements
import ImbalancedChen.Part3OriginalTwistedSqrtGram
import ImbalancedChen.Part3OriginalTwistedSqrtAnalysis
import ImbalancedChen.Part3OriginalTwistedSqrtTaylor
import ImbalancedChen.Part3OriginalTwistedKloosterman
import Lean

#print axioms OAI.Problem337.ExponentialSum.first_derivative_sum_bound_either_succ
#print axioms ImbalancedChen.Part3.IntervalHarmonicPairBoundSourceOnly.reciprocal_sum_le_one_add_log
#print axioms ImbalancedChen.Part3.OriginalKloostermanFiniteGram20261202.finite_gram_operator_le
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtIncrements20261113.kernel_residue
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtIncrements20261113.kernel_block
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtGram20261113.gram_row_sum
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.full_row_energy
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.separated_bound
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.separated_eq_kloosterman
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.weightBill_sum
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.factor_hasSum
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.leftWeight_norm
#print axioms ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.rightWeight_norm
#print axioms ImbalancedChen.Part3.OriginalTwistedKloosterman20261113.twisted_form_bound

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`OAI.Problem337.ExponentialSum.first_derivative_sum_bound_either_succ, `ImbalancedChen.Part3.IntervalHarmonicPairBoundSourceOnly.reciprocal_sum_le_one_add_log, `ImbalancedChen.Part3.OriginalKloostermanFiniteGram20261202.finite_gram_operator_le, `ImbalancedChen.Part3.OriginalTwistedSqrtIncrements20261113.kernel_residue, `ImbalancedChen.Part3.OriginalTwistedSqrtIncrements20261113.kernel_block, `ImbalancedChen.Part3.OriginalTwistedSqrtGram20261113.gram_row_sum, `ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.full_row_energy, `ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.separated_bound, `ImbalancedChen.Part3.OriginalTwistedSqrtAnalysis20261113.separated_eq_kloosterman, `ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.weightBill_sum, `ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.factor_hasSum, `ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.leftWeight_norm, `ImbalancedChen.Part3.OriginalTwistedSqrtTaylor20261113.rightWeight_norm, `ImbalancedChen.Part3.OriginalTwistedKloosterman20261113.twisted_form_bound]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_regular_twisted_kloosterman_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_REGULAR_TWISTED_KLOOSTERMAN_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
