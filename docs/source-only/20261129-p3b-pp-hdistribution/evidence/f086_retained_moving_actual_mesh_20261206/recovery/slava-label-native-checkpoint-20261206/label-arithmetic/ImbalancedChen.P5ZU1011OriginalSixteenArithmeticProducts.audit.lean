import ImbalancedChen.P5ZU1011OriginalSixteenArithmeticProducts
import Lean
open Lean Elab Command in
set_option maxHeartbeats 2000000 in
run_elab do
  let env ← getEnv
  let some idx := env.getModuleIdx? `ImbalancedChen.P5ZU1011OriginalSixteenArithmeticProducts | throwError "Missing module"
  let names := env.constants.fold (init := #[]) (fun acc n _ => if env.getModuleIdxFor? n == some idx then acc.push n else acc)
  if names.isEmpty then throwError "Empty module declaration inventory"
  for n in names do
    let ax ← Lean.collectAxioms n
    for x in ax do
      unless x == `propext || x == `Classical.choice || x == `Quot.sound do
        throwError "Disallowed axiom {x} in {n}"
  logInfo m!"OWNED DECLARATIONS AXIOM AUDIT PASS: {names.size}"

set_option pp.proofs false
#print ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates_strictAnti
#print axioms ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates_strictAnti
#print ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.selected_remainder_totient
#print axioms ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.selected_remainder_totient
#print ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.actual_original_square_gates
#print axioms ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.actual_original_square_gates
