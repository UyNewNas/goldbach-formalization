import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
F096.additive: the integral accounting lemma only.
The deleted integral is of the SAME integrand on P ∩ mask.
No bound for an arithmetic count is subtracted; the actual positive-count
estimate on the retained domain is a separate, not-yet-supplied obligation.
-/
namespace ImbalancedChen.F096Additive

open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem retained_integral_eq (P mask : Set X) (M : X → ℝ)
    (hP : MeasurableSet P) (hmask : MeasurableSet mask)
    (hM : IntegrableOn M P μ) :
    (∫ x in P \ mask, M x ∂μ) =
      (∫ x in P, M x ∂μ) - (∫ x in P ∩ mask, M x ∂μ) := by
  have heq : P \ mask = P \ (P ∩ mask) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, fun h => hx.2 h.2⟩
    · intro hx
      exact ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
  rw [heq, setIntegral_sdiff (hP.inter hmask) hM inter_subset_left]

theorem endpoint_margin :
    (558583 / 1000000000 : ℝ) <
      55858378943374979 / 100000000000000000000 := by
  norm_num

/-- Strict retained-integral budget, with both crop and extra gain paid
from one deleted integral. This is not an arithmetic counting theorem. -/
theorem retained_integral_lt (P mask : Set X) (M : X → ℝ)
    (upper crop : ℝ)
    (hP : MeasurableSet P) (hmask : MeasurableSet mask)
    (hM : IntegrableOn M P μ)
    (hfull : (∫ x in P, M x ∂μ) ≤ upper)
    (hdeleted : crop + (55858378943374979 / 100000000000000000000 : ℝ)
      ≤ ∫ x in P ∩ mask, M x ∂μ) :
    (∫ x in P \ mask, M x ∂μ) < upper - crop - 558583 / 1000000000 := by
  rw [retained_integral_eq P mask M hP hmask hM]
  linarith only [hfull, hdeleted, endpoint_margin]

end ImbalancedChen.F096Additive
