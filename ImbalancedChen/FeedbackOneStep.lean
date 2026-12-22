import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace ImbalancedChen.FeedbackOneStep

-- On a squarefree R^(1/s0)-rough quotient, k is the number of
-- factors in [R^(1/s0), R^(1/s)). The switched triple selects the two
-- smallest factors and any third larger factor in the same band.
def signedWeight (k : ℤ) : ℤ := 2 - k + max (k-2) 0

theorem case_identity (k : ℤ) : signedWeight k = max (2-k) 0 := by
  unfold signedWeight
  omega

theorem pointwise (k : ℤ) (hk : 0 ≤ k) :
    2 * (if k=0 then 1 else 0) ≤ signedWeight k := by
  rw [case_identity]
  split_ifs <;> omega

-- The I/4 normalization and coefficient 1/2 in the pointwise inequality
-- imply the exact switched charge K I/8. This is only arithmetic glue.
theorem switchedCharge (K I : ℝ) :
    (1/2 : ℝ) * (K * (I/4)) = K*I/8 := by ring

#print axioms case_identity
#print axioms pointwise
#print axioms switchedCharge

end ImbalancedChen.FeedbackOneStep
