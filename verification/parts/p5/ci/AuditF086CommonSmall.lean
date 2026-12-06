import ImbalancedChen.P5ZU1011OriginalSixteenNearCapCommonSmallParameters
import ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient
import Lean

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`ImbalancedChen.P5ZU1011OriginalSixteenNearCapCommonSmallParameters, `ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient] do
    let some idx := env.getModuleIdx? m | throwError "Missing exact target module {m}"
    let names := env.constants.fold (init := #[]) (fun acc n _ =>
      if env.getModuleIdxFor? n == some idx then acc.push n else acc)
    if names.isEmpty then throwError "Empty declaration inventory for {m}"
    for n in names do
      for a in ← Lean.collectAxioms n do
        unless a == `propext || a == `Classical.choice || a == `Quot.sound do
          throwError "Disallowed axiom {a} in {n}"
      let some decl := env.find? n | throwError "Missing declaration {n}"
      let pp ← liftTermElabM <| Lean.Meta.ppExpr decl.type
      logInfo m!"CHECKED_DECLARATION {n} : {pp}"
    logInfo m!"OWNED_DECLARATIONS_AUDIT_PASS {m} {names.size}"
#check ImbalancedChen.P5Z.U1011OriginalSixteenNearCapCommonSmallParameters.selected_W_common_beta_monomials
#check ImbalancedChen.P5Z.U1011OriginalSixteenNearCapCommonSmallParameters.actual_selected_common_bounds
#check ImbalancedChen.P5Z.ActualNormalizedPrimeLabelCoefficient.gamma_abs_le_one
