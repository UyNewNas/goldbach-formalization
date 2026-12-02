import ImbalancedChen.PowerErrorBudget
import Lean

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots := #[
    `ImbalancedChen.singularNormalization,
    `ImbalancedChen.singularSeries,
    `ImbalancedChen.twinPrimeConstant,
    `ImbalancedChen.twinPrimeConstant_pos,
    `ImbalancedChen.singularNormalization_lower,
    `ImbalancedChen.eventually_powerLog_le_singularNormalization]
  let mut rendered : Array String := #[]
  for n in roots do
    let some ci := env.find? n | throwError "Missing {n}"
    let valueHash := (ci.value? true).map Expr.hash
    logInfo m!"NORMALIZATION {n} {ci.type.hash} {valueHash}"
    rendered := rendered.push (n.toString ++ "\n" ++ reprStr ci.type ++ "\n" ++ reprStr (ci.value? true))
  liftIO <| IO.FS.writeFile "normalization_declarations.txt" ("\n".intercalate rendered.toList ++ "\n")

#print axioms ImbalancedChen.eventually_powerLog_le_singularNormalization
