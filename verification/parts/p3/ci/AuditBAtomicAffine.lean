import ImbalancedChen.P2OriginalFourthCapProducerInterface
import ImbalancedChen.P5ZU1011OriginalSixteenBoxCertificates
import ImbalancedChen.P3BActualRetainedMovingEndpointOrder
import Lean

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some extracted := env.getModuleIdx? `ImbalancedChen.P2OriginalFourthCapAffine
    | throwError "Missing affine ownership module"
  for n in [``ImbalancedChen.P2OriginalFourthCapProducerInterface.Affine.eval,
      ``ImbalancedChen.P2OriginalFourthCapProducerInterface.Affine.lower_le_eval] do
    unless env.getModuleIdxFor? n == some extracted do
      throwError "Moved affine declaration has wrong owner {n}"
  for m in [`ImbalancedChen.P2OriginalFourthCapAffine, `ImbalancedChen.P2OriginalFourthCapProducerInterface, `ImbalancedChen.P5ZU1011OriginalSixteenBoxCertificates, `ImbalancedChen.P3BRetainedMovingMeshOrder, `ImbalancedChen.P3BActualRetainedMovingEndpointOrder] do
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
