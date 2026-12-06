import ImbalancedChen.P5ZU1011OriginalSixteenStaticNativeCompiler
import Lean

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`ImbalancedChen.P5ZU1011OriginalSixteenStaticCellWinner,
            `ImbalancedChen.P5ZU1011OriginalSixteenStaticNativeCompiler] do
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
