import ImbalancedChen.P3BSharpTwoLongCompletion
import Batteries.Tactic.OpenPrivate

/-! The sharp interval completion applies to the literal Brun divisor sums. -/

namespace ImbalancedChen.P3BSharpTwoLongBrun

noncomputable section
open Finset Part3 P3BSharpTwoLongCompletion
open scoped BigOperators

open private twoLongProductError_eq_sum_kernel from ImbalancedChen.Part3TwoLongBrunComparison

/-- Both endpoints are divided in the natural numbers. The lower endpoint
remains excluded and the upper endpoint remains included. -/
theorem twoLongQuotientCarrier_Ioc (L U : ℕ) {d : ℕ} (hd : 0 < d) :
    twoLongQuotientCarrier (Ioc L U) d = Ioc (L / d) (U / d) := by
  ext n
  rw [mem_twoLongQuotientCarrier _ hd]
  simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.mul_comm d n]

/-- Per modulus cost for the unweighted sharp rectangle. -/
def sharpCompletionCost (q : ℕ) : ℝ :=
  4 * (q.divisors.card : ℝ)^2 * (1 + Real.log q)^2 * (Real.sqrt q + 1 / q.totient)

/-- The two literal divisor expansions are completed at their quotient
endpoints, with the multiplier updated to `m * d * e` in both terms. -/
theorem norm_twoLongProductError_Ioc_divisorExpansion_le
    (q a m L U M V : ℕ) (D E : Finset ℕ) (c b : ℕ → ℂ)
    (hq : 0 < q) (ha : a.Coprime q)
    (hD : ∀ d ∈ D, 0 < d) (hE : ∀ e ∈ E, 0 < e) :
    ‖twoLongProductError q a m (Ioc L U) (Ioc M V) (fun n k =>
        part3DivisorExpansion D c n * part3DivisorExpansion E b k)‖ ≤
      ((∑ d ∈ D, ‖c d‖) * ∑ e ∈ E, ‖b e‖) * sharpCompletionCost q := by
  have h := twoLongProductError_divisorExpansion_eq_sum q a m (Ioc L U) (Ioc M V) D E
    (fun _ => 1) (fun _ => 1) c b hD hE
  simp only [one_mul] at h
  rw [h]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ E, ‖c d‖ * ‖b e‖ * sharpCompletionCost q := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
      rw [norm_mul, norm_mul, twoLongQuotientCarrier_Ioc L U (hD d hd),
        twoLongQuotientCarrier_Ioc M V (hE e he)]
      exact mul_le_mul_of_nonneg_left (norm_twoLongProductError_Ioc_one_le q a (m * d * e)
        (L / d) (U / d) (M / e) (V / e) hq ha) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [sum_mul D (fun d => ‖c d‖), sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum, sum_mul]

private theorem norm_twoLongProductError_Ioc_divisorExpansion_le_box
    (q a m L U M V Y : ℕ) (D E : Finset ℕ) (c b : ℕ → ℂ)
    (hq : 0 < q) (ha : a.Coprime q) (hD : D ⊆ Icc 1 Y) (hE : E ⊆ Icc 1 Y)
    (hc : ∀ d ∈ D, ‖c d‖ ≤ 1) (hb : ∀ e ∈ E, ‖b e‖ ≤ 1) :
    ‖twoLongProductError q a m (Ioc L U) (Ioc M V) (fun n k =>
        part3DivisorExpansion D c n * part3DivisorExpansion E b k)‖ ≤
      (Y : ℝ)^2 * sharpCompletionCost q := by
  have hSum (F : Finset ℕ) (f : ℕ → ℂ) (hF : F ⊆ Icc 1 Y)
      (hf : ∀ n ∈ F, ‖f n‖ ≤ 1) : (∑ n ∈ F, ‖f n‖) ≤ (Y : ℝ) := by
    have hCard : F.card ≤ Y := (card_le_card hF).trans_eq (by simp)
    calc
      _ ≤ ∑ _n ∈ F, (1 : ℝ) := sum_le_sum hf
      _ = (F.card : ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr hCard
  refine (norm_twoLongProductError_Ioc_divisorExpansion_le q a m L U M V D E c b hq ha
    (fun d hd => (mem_Icc.mp (hD hd)).1) (fun e he => (mem_Icc.mp (hE he)).1)).trans ?_
  rw [pow_two]
  apply mul_le_mul_of_nonneg_right _ (by unfold sharpCompletionCost; positivity)
  exact mul_le_mul (hSum D c hD hc) (hSum E b hE hb) (sum_nonneg fun _ _ => norm_nonneg _)
    (Nat.cast_nonneg _)

private def brunCoeff (d : ℕ) : ℂ := (-1 : ℂ) ^ d.primeFactors.card

private theorem brunProjector_eq_expansion (P : Finset ℕ) (h n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (brunProjector P h n : ℂ) = part3DivisorExpansion (brunDivisors P h) brunCoeff n := by
  simp only [brunProjector_eq_divisor_sum P h n hP, part3DivisorExpansion, brunCoeff,
    Int.cast_sum, apply_ite ((↑) : ℤ → ℂ), Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero]

private theorem brunGap_eq_expansion (P : Finset ℕ) (h n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h) :
    ((brunProjector P h n - brunProjector P (h + 1) n : ℤ) : ℂ) =
      part3DivisorExpansion (brunGapDivisors P h) (fun _ => 1) n := by
  simp only [brunProjector_gap_eq_divisor_sum P h n hP hh, part3DivisorExpansion,
    Int.cast_sum, apply_ite ((↑) : ℤ → ℂ), Int.cast_one, Int.cast_zero]

private theorem norm_brunCoeff (d : ℕ) : ‖brunCoeff d‖ = 1 := by simp [brunCoeff]

/-- The signed upper projectors on the original sharp rectangle. -/
theorem norm_twoLongProductError_Ioc_brunUpper_le
    (q a m L U M V z h : ℕ) (P : Finset ℕ)
    (hq : 0 < q) (ha : a.Coprime q) (hz : 1 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    ‖twoLongProductError q a m (Ioc L U) (Ioc M V) (fun n k =>
        ((brunProjector P h n * brunProjector P h k : ℤ) : ℂ))‖ ≤
      ((z : ℝ) ^ h)^2 * sharpCompletionCost q := by
  have hD := brunDivisors_subset_Icc P z h hz hP
  simp only [Int.cast_mul, brunProjector_eq_expansion P h _ (fun p hp => (hP p hp).1)]
  simpa only [Nat.cast_pow] using norm_twoLongProductError_Ioc_divisorExpansion_le_box
    q a m L U M V (z ^ h) (brunDivisors P h) (brunDivisors P h) brunCoeff brunCoeff
    hq ha hD hD (fun d _ => (norm_brunCoeff d).le) (fun d _ => (norm_brunCoeff d).le)

/-- The two terms of the positive comparison gap keep the exact primitive
mean of the original interval rectangle. -/
theorem norm_twoLongProductError_Ioc_brunGap_le
    (q a m L U M V z h : ℕ) (P : Finset ℕ)
    (hq : 0 < q) (ha : a.Coprime q) (hz : 1 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z)
    (hh : Even h) :
    ‖twoLongProductError q a m (Ioc L U) (Ioc M V) (fun n k => (twoLongBrunGap P h n k : ℂ))‖ ≤
      2 * (((z : ℝ) ^ (h + 1))^2 * sharpCompletionCost q) := by
  let D := brunDivisors P h
  let E := brunGapDivisors P h
  let Y := z ^ (h + 1)
  have hD : D ⊆ Icc 1 Y := (brunDivisors_subset_Icc P z h hz hP).trans
    (Icc_subset_Icc_right (pow_le_pow_right₀ hz (Nat.le_succ h)))
  have hE : E ⊆ Icc 1 Y := brunGapDivisors_subset_Icc P z h hz hP
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime := (hP p hp).1
  let F (n k : ℕ) : ℂ := part3DivisorExpansion E (fun _ => 1) n * part3DivisorExpansion D brunCoeff k
  let G (n k : ℕ) : ℂ := part3DivisorExpansion D brunCoeff n * part3DivisorExpansion E (fun _ => 1) k
  have hgap : (fun n k => (twoLongBrunGap P h n k : ℂ)) = fun n k => F n k + G n k := by
    funext n k
    simp only [twoLongBrunGap, Int.cast_add, Int.cast_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, brunProjector_eq_expansion P h _ hPrime, brunGap_eq_expansion P h _ hPrime hh,
      F, G, D, E]
  have hsplit : twoLongProductError q a m (Ioc L U) (Ioc M V) (fun n k => F n k + G n k) =
      twoLongProductError q a m (Ioc L U) (Ioc M V) F +
        twoLongProductError q a m (Ioc L U) (Ioc M V) G := by
    simp only [twoLongProductError_eq_sum_kernel, add_mul, sum_add_distrib]
  have hF : ‖twoLongProductError q a m (Ioc L U) (Ioc M V) F‖ ≤ (Y : ℝ)^2 * sharpCompletionCost q :=
    norm_twoLongProductError_Ioc_divisorExpansion_le_box q a m L U M V Y E D (fun _ => 1) brunCoeff
      hq ha hE hD (fun _ _ => by simp) (fun d _ => (norm_brunCoeff d).le)
  have hG : ‖twoLongProductError q a m (Ioc L U) (Ioc M V) G‖ ≤ (Y : ℝ)^2 * sharpCompletionCost q :=
    norm_twoLongProductError_Ioc_divisorExpansion_le_box q a m L U M V Y D E brunCoeff (fun _ => 1)
      hq ha hD hE (fun d _ => (norm_brunCoeff d).le) (fun _ _ => by simp)
  rw [hgap, hsplit]
  simpa only [Y, Nat.cast_pow, two_mul] using (norm_add_le _ _).trans (add_le_add hF hG)

end
end ImbalancedChen.P3BSharpTwoLongBrun
