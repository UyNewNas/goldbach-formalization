import ReciprocalPairPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

namespace ImbalancedChen.Part3
noncomputable section
open Finset
open scoped BigOperators

/-- Literal variation of the reciprocal phase in the existing Abel
consumer, without importing the complete two-long Mellin closure. -/
theorem reciprocal_phase_Ioc_variation_le
    (L l u : ℕ) (C : ℤ) (hL : 0 < L) (hlu : l < u) :
    let f (q : ℕ) := Complex.exp
      (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ)))
    ‖f u‖ + ∑ q ∈ Ioc l (u-1), ‖f (q+1)-f q‖ ≤
      1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ) := by
  let T : ℝ := 2*Real.pi*(C : ℝ)/(L : ℝ)
  let f (q : ℕ) := Complex.exp
    (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ)))
  have hf (q : ℕ) : f q = Complex.exp (Complex.I * ((T/(q : ℝ) : ℝ) : ℂ)) := by
    unfold f T
    push_cast
    congr 1
    ring
  have hn (q : ℕ) : ‖f q‖ = 1 := by
    rw [hf, Complex.norm_exp]
    simp [Complex.mul_re]
  have hstep (q : ℕ) (hq : 0 < q) :
      ‖f (q+1)-f q‖ ≤ |T| * ((1 : ℝ)/q - (1 : ℝ)/(q+1 : ℕ)) := by
    let x : ℝ := T/(q+1 : ℕ)
    let y : ℝ := T/q
    have he : f (q+1) = f q * Complex.exp (Complex.I * ((x-y : ℝ) : ℂ)) := by
      rw [hf, hf, ← Complex.exp_add]
      congr 1
      dsimp [x,y]
      push_cast
      ring
    have hr : (1 : ℝ)/(q+1 : ℕ) ≤ (1 : ℝ)/q :=
      one_div_le_one_div_of_le (by exact_mod_cast hq)
        (by exact_mod_cast Nat.le_succ q)
    calc
      _ = ‖f q * (Complex.exp (Complex.I * ((x-y : ℝ) : ℂ))-1)‖ := by
        rw [he, mul_sub, mul_one]
      _ = ‖Complex.exp (Complex.I * ((x-y : ℝ) : ℂ))-1‖ := by
        rw [norm_mul, hn, one_mul]
      _ ≤ ‖x-y‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = _ := by
        rw [Real.norm_eq_abs]
        have hxy : x-y = T*((1 : ℝ)/(q+1 : ℕ)-(1 : ℝ)/q) := by
          dsimp [x,y]
          ring
        rw [hxy, abs_mul, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
  have hI : Ioc l (u-1) = Ico (l+1) u := by
    ext q
    simp only [mem_Ioc, mem_Ico]
    omega
  have htel : (∑ q ∈ Ico (l+1) u, ((1 : ℝ)/q-(1 : ℝ)/(q+1 : ℕ))) =
      (1 : ℝ)/(l+1 : ℕ)-(1 : ℝ)/u := by
    calc
      _ = -(∑ q ∈ Ico (l+1) u, ((1 : ℝ)/(q+1 : ℕ)-(1 : ℝ)/q)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [sum_Ico_sub (fun q : ℕ => (1 : ℝ)/q) (by omega : l+1 ≤ u)]
        ring
  have hT : |T| = 2*Real.pi * |(C : ℝ)|/(L : ℝ) := by
    unfold T
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)*Real.pi),
      abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) from (Nat.cast_pos.mpr hL).le)]
  change ‖f u‖ + ∑ q ∈ Ioc l (u-1), ‖f (q+1)-f q‖ ≤ _
  rw [hn, hI]
  refine add_le_add (le_refl (1 : ℝ)) ?_
  calc
    _ ≤ ∑ q ∈ Ico (l+1) u, |T| * ((1 : ℝ)/q-(1 : ℝ)/(q+1 : ℕ)) :=
      sum_le_sum (fun q hq => hstep q (by have := (mem_Ico.mp hq).1; omega))
    _ = |T| * ((1 : ℝ)/(l+1 : ℕ)-(1 : ℝ)/u) := by rw [← mul_sum, htel]
    _ ≤ |T| * ((1 : ℝ)/(l+1 : ℕ)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (abs_nonneg T)
    _ = _ := by rw [hT]; ring

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le
