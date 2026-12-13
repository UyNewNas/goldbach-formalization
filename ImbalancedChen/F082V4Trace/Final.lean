import ImbalancedChen.F082V4Trace.Trace154

namespace ImbalancedChen.F082V4.Trace
open Frozen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem plateauActual : ∀ b i, iterate logs bank 154 b i = iterate logs bank 153 b i := by
  rw [iterate154, iterate153]
  decide
theorem actualDepths : iterate logs bank 248 = iterate logs bank 153 ∧ iterate logs bank 312 = iterate logs bank 153 ∧ iterate logs bank 430 = iterate logs bank 153 := depths_from153 logs bank plateauActual
theorem archive248_le : ∀ b i, archive248 b i ≤ iterate logs bank 248 b i := by
  rw [actualDepths.1, iterate153]
  decide
theorem archive312_le : ∀ b i, archive312 b i ≤ iterate logs bank 312 b i := by
  rw [actualDepths.2.1, iterate153]
  decide
theorem archive430_eq : iterate logs bank 430 = archive430 := by
  rw [actualDepths.2.2, iterate153]
  funext b i
  exact (show ∀ b i, state153 b i = archive430 b i from by decide) b i
#print axioms archive248_le
#print axioms archive312_le
#print axioms archive430_eq
end ImbalancedChen.F082V4.Trace
