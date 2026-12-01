import ImbalancedChen.P3BSharpTwoLongBrun
import ImbalancedChen.Part3RoughAuxiliarySWMellin
import Mathlib.Algebra.BigOperators.Module
import Batteries.Tactic.OpenPrivate

/-! Sharp-rectangle Abel payment for the genuine two-long Brun terms.
The prefix kernel is the complete progression minus the primitive
coprime mean; the weights do not alter the modulus or short multiplier. -/

namespace ImbalancedChen.P3BSharpTwoLongMellin

noncomputable section
open Finset Part3 P3BSharpTwoLongBrun
open scoped BigOperators
open private twoLongDiscrepancyKernel twoLongProductError_eq_sum_kernel from ImbalancedChen.Part3TwoLongBrunComparison

/-- Endpoint plus the discrete variation on the right-closed interval. -/
def intervalVariation (L H : ℕ) (f : ℕ → ℂ) : ℝ :=
  ‖f H‖ + ∑ n ∈ Ioc L (H - 1), ‖f (n + 1) - f n‖

theorem intervalVariation_nonneg (L H : ℕ) (f : ℕ → ℂ) :
    0 ≤ intervalVariation L H f :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

/-- Discrete Abel with literal Ioc prefixes; the lower endpoint
has zero prefix, including an empty interval. -/
private theorem weighted_Ioc_prefix_bound
    (L H : ℕ) (f k : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ U ≤ H, ‖∑ n ∈ Ioc L U, k n‖ ≤ B) :
    ‖∑ n ∈ Ioc L H, f n * k n‖ ≤ intervalVariation L H f * B := by
  classical
  by_cases hLH : L < H
  · let g (n : ℕ) := if L < n then k n else 0
    have heq (U : ℕ) :
        (∑ n ∈ range (U + 1), g n) = ∑ n ∈ Ioc L U, k n := by
      simp only [g, ← sum_filter]
      congr 1
      ext n
      simp only [mem_Ioc, mem_filter, mem_range]
      omega
    have hweighted : (∑ n ∈ Ioc L H, f n * k n) =
        ∑ n ∈ Ioc L H, f n * g n := by
      apply sum_congr rfl
      intro n hn
      simp only [g, if_pos (mem_Ioc.mp hn).1]
    have hAbel := sum_Ioc_by_parts f g hLH
    simp only [smul_eq_mul, heq, Ioc_self, sum_empty, mul_zero, sub_zero] at hAbel
    rw [hweighted, hAbel]
    calc
      _ ≤ ‖f H * (∑ n ∈ Ioc L H, k n)‖ +
          ‖∑ n ∈ Ioc L (H - 1), (f (n+1) - f n) * (∑ u ∈ Ioc L n, k u)‖ :=
        norm_sub_le _ _
      _ ≤ ‖f H‖ * B + ∑ n ∈ Ioc L (H - 1), ‖f (n+1) - f n‖ * B := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hp H le_rfl) (norm_nonneg _)
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hp n ((mem_Ioc.mp hn).2.trans (Nat.sub_le _ _))) (norm_nonneg _)
      _ = _ := by rw [intervalVariation, add_mul, sum_mul]
  · rw [Ioc_eq_empty_of_le (Nat.le_of_not_gt hLH)]
    simp only [sum_empty, norm_zero]
    exact mul_nonneg (intervalVariation_nonneg L H f) hB

/-- The same arithmetic coefficient on both sides of the exact
primitive discrepancy is weighted by two arbitrary complex profiles.
Only the prefix bound and two endpoint-variation budgets are consumed. -/
theorem norm_twoLongProductError_Ioc_weighted_le
    (q a m L H M V : ℕ) (k : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ U ≤ H, ∀ W ≤ V,
      ‖twoLongProductError q a m (Ioc L U) (Ioc M W) k‖ ≤ B) :
    ‖twoLongProductError q a m (Ioc L H) (Ioc M V)
      (fun n v => f n * g v * k n v)‖ ≤
      intervalVariation L H f * intervalVariation M V g * B := by
  let K (n v : ℕ) := k n v * twoLongDiscrepancyKernel q a (m*n*v)
  have hprefix (U : ℕ) (hU : U ≤ H) :
      ‖∑ n ∈ Ioc L U, ∑ v ∈ Ioc M V, g v * K n v‖ ≤
        intervalVariation M V g * B := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    apply weighted_Ioc_prefix_bound M V g (fun v => ∑ n ∈ Ioc L U, K n v) B hB
    intro W hW
    rw [sum_comm]
    exact (by simpa only [twoLongProductError_eq_sum_kernel, K] using hp U hU W hW)
  rw [twoLongProductError_eq_sum_kernel]
  have heq :
      (∑ n ∈ Ioc L H, ∑ v ∈ Ioc M V, f n * g v * k n v *
        twoLongDiscrepancyKernel q a (m*n*v)) =
      ∑ n ∈ Ioc L H, f n * (∑ v ∈ Ioc M V, g v * K n v) := by
    simp only [mul_sum, K]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro v _
    ring
  rw [heq]
  simpa only [mul_assoc] using weighted_Ioc_prefix_bound L H f
    (fun n => ∑ v ∈ Ioc M V, g v * K n v)
    (intervalVariation M V g * B) (mul_nonneg (intervalVariation_nonneg M V g) hB) hprefix

/-- Sharp Brun projectors with the original logarithmic/Mellin weights. -/
theorem norm_twoLongProductError_Ioc_brunUpper_weighted_le
    (q a m L H M V z h : ℕ) (P : Finset ℕ) (f g : ℕ → ℂ)
    (hq : 0 < q) (ha : a.Coprime q) (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    ‖twoLongProductError q a m (Ioc L H) (Ioc M V)
        (fun n v => f n * g v *
          ((brunProjector P h n * brunProjector P h v : ℤ) : ℂ))‖ ≤
      intervalVariation L H f * intervalVariation M V g *
        (((z : ℝ)^h)^2 * sharpCompletionCost q) :=
  norm_twoLongProductError_Ioc_weighted_le q a m L H M V _ f g _
    (by unfold sharpCompletionCost; positivity)
    (fun U _ W _ => norm_twoLongProductError_Ioc_brunUpper_le
      q a m L U M W z h P hq ha hz hP)

/-- The positive Brun gap on those same weighted right-closed prefixes. -/
theorem norm_twoLongProductError_Ioc_brunGap_weighted_le
    (q a m L H M V z h : ℕ) (P : Finset ℕ) (f g : ℕ → ℂ)
    (hq : 0 < q) (ha : a.Coprime q) (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hh : Even h) :
    ‖twoLongProductError q a m (Ioc L H) (Ioc M V)
        (fun n v => f n * g v * (twoLongBrunGap P h n v : ℂ))‖ ≤
      intervalVariation L H f * intervalVariation M V g *
        (2 * (((z : ℝ)^(h+1))^2 * sharpCompletionCost q)) :=
  norm_twoLongProductError_Ioc_weighted_le q a m L H M V _ f g _
    (by unfold sharpCompletionCost; positivity)
    (fun U _ W _ => norm_twoLongProductError_Ioc_brunGap_le
      q a m L U M W z h P hq ha hz hP hh)

end
end ImbalancedChen.P3BSharpTwoLongMellin

#print axioms ImbalancedChen.P3BSharpTwoLongMellin.norm_twoLongProductError_Ioc_weighted_le
#print axioms ImbalancedChen.P3BSharpTwoLongMellin.norm_twoLongProductError_Ioc_brunUpper_weighted_le
#print axioms ImbalancedChen.P3BSharpTwoLongMellin.norm_twoLongProductError_Ioc_brunGap_weighted_le

