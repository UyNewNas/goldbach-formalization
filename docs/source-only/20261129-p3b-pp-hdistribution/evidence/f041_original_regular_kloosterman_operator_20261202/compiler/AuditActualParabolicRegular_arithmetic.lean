import ImbalancedChen.Part3KloostermanCompleteSecondMoment
import ImbalancedChen.Part3FiniteUnitInverseL2
import ImbalancedChen.Part3OriginalKloostermanOperatorL2
import ImbalancedChen.Part3KloostermanConjugation
import ImbalancedChen.Part3WrappedIntervalOccupancy
import ImbalancedChen.Part3OriginalIntervalFoldedKloosterman
import Lean

#print axioms ImbalancedChen.Part3.OriginalSmoothPoissonTail.CompleteSecondMomentSourceOnly.complete_additive_energy
#print axioms ImbalancedChen.Part3.OriginalSmoothPoissonTail.CompleteSecondMomentSourceOnly.kloosterman_complete_second_moment
#print axioms ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.unitInversePullback_energy
#print axioms ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.originalOperator_energy_le
#print axioms ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.unitMode_attains_operator_energy
#print axioms ImbalancedChen.Part3.KloostermanConjugation.star_kloosterman_eq
#print axioms ImbalancedChen.Part3.ActualCommonIntervalCompletionParsevalSourceOnly.wrappedOccupancy_eq_quot_or_succ
#print axioms ImbalancedChen.Part3.OriginalIntervalFoldedKloosterman20261113.rectangular_identity
#print axioms ImbalancedChen.Part3.OriginalIntervalFoldedKloosterman20261113.rectangular_bound

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalSmoothPoissonTail.CompleteSecondMomentSourceOnly.complete_additive_energy, `ImbalancedChen.Part3.OriginalSmoothPoissonTail.CompleteSecondMomentSourceOnly.kloosterman_complete_second_moment, `ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.unitInversePullback_energy, `ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.originalOperator_energy_le, `ImbalancedChen.Part3.OriginalSmoothPoissonTail.FiniteOperator20261026b.unitMode_attains_operator_energy, `ImbalancedChen.Part3.KloostermanConjugation.star_kloosterman_eq, `ImbalancedChen.Part3.ActualCommonIntervalCompletionParsevalSourceOnly.wrappedOccupancy_eq_quot_or_succ, `ImbalancedChen.Part3.OriginalIntervalFoldedKloosterman20261113.rectangular_identity, `ImbalancedChen.Part3.OriginalIntervalFoldedKloosterman20261113.rectangular_bound]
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
  liftIO <| IO.FS.writeFile "f041_original_parabolic_regular_arithmetic_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_PARABOLIC_REGULAR_ARITHMETIC_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
