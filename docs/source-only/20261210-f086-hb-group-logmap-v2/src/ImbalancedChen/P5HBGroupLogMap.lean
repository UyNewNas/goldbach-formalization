import ImbalancedChen.P5HBLogFourierSlots
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace ImbalancedChen.P5Z.HBGroupLogMap
noncomputable section
open Classical
open scoped BigOperators ContDiff
open HBLogFourierSlots

/-- The real original-group product, keeping each HB occurrence labelled. -/
def groupValue {m k : ℕ} (owner : Fin m → Fin k) (U : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (a : Fin k) : ℝ :=
  ∏ b ∈ Finset.univ.filter (fun b => owner b = a), U b * Real.exp (u b)

theorem groupValue_contDiff {m k : ℕ} (owner : Fin m → Fin k)
    (U : Fin m → ℝ) (a : Fin k) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin m) => groupValue owner U u a) := by
  unfold groupValue
  apply contDiff_prod
  intro b hb
  exact contDiff_const.mul (Real.contDiff_exp.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff))

theorem groupValue_logPoint {m k : ℕ} (owner : Fin m → Fin k)
    (U : Fin m → ℝ) (p : Fin m → ℕ) (hU : ∀ b, 0 < U b) (hp : ∀ b, 0 < p b)
    (a : Fin k) :
    groupValue owner U (logPoint U p) a =
      ((∏ b ∈ Finset.univ.filter (fun b => owner b = a), p b : ℕ) : ℝ) := by
  unfold groupValue
  push_cast
  apply Finset.prod_congr rfl
  intro b hb
  change U b * Real.exp (Real.log ((p b : ℝ) / U b)) = _
  rw [Real.exp_log (div_pos (by exact_mod_cast hp b) (hU b))]
  rw [mul_comm, div_mul_cancel₀ _ (hU b).ne']

end
end ImbalancedChen.P5Z.HBGroupLogMap
