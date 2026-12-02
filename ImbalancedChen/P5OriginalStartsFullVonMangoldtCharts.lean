import ImbalancedChen.P5OriginalStartsFullVonMangoldtTail
import ImbalancedChen.P5OriginalStartsSmoothChartDerivativeBudget

/-!
The actual full-carrier von Mangoldt starts are expanded in the original
dyadic charts before a convolution identity is used. The arithmetic
factor Lambda(n)/log(n), complete physical modulus and exact coprime mean
are retained. The chart is independent of the modulus and of the policy.

Source: coefficient-appendix.tex, coef:prime-product-insertion, frozen
manuscript b09e5791235ea2249ebc100db9d728251b276efa. This exact expansion
and its geometric derivative supplier do not prove arithmetic cancellation.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open scoped Classical BigOperators
open P5OriginalStartsCommonBetaCount P5S1SingletonPP

/-- The actual normalized von Mangoldt weight on one original chart. -/
def singletonSmoothMangoldtChartWeight (kappa : ℝ) (N j n : ℕ) : ℝ :=
  singletonSmoothChartWeight kappa N j ((n : ℝ) / (2 : ℝ) ^ j) *
    (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))

/-- The finite dyadic partition is exact on the full inclusive integer
prefix. Zero is handled by its genuine zero von Mangoldt coefficient. -/
theorem singletonSmoothMangoldtWeight_eq_sum_originalCharts
    (kappa : ℝ) (N n : ℕ) (hn : n ≤ 2 * N) :
    singletonSmoothMangoldtWeight kappa N n =
      ∑ j ∈ Finset.range (Nat.log 2 (2 * N) + 2),
        singletonSmoothMangoldtChartWeight kappa N j n := by
  by_cases hn0 : n = 0
  · subst n
    simp [singletonSmoothMangoldtWeight, singletonSmoothMangoldtChartWeight]
  let H := Nat.log 2 (2 * N) + 2
  have hlo : 2 ≤ (n : ℝ) / (2 : ℝ) ^ ((0 : ℤ) - 1) := by
    have hpos : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
    norm_num
    linarith only [hpos]
  have hhi : (n : ℝ) / (2 : ℝ) ^ ((0 : ℤ) - 1 + (H : ℤ)) ≤ 1 := by
    have hindex : (0 : ℤ) - 1 + (H : ℤ) =
        ((Nat.log 2 (2 * N) + 1 : ℕ) : ℤ) := by
      dsimp only [H]
      omega
    rw [hindex, zpow_natCast, div_le_one (by positivity)]
    exact_mod_cast hn.trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (2 * N)).le
  have hpartition := Part3.originalDyadicWindow_sum_eq_one
    singletonStartsDyadicCutoff 0 H (n : ℝ)
    (fun x hx => Real.smoothTransition.one_of_one_le (by linarith only [hx]))
    (fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith only [hx])) hlo hhi
  simp only [zero_add] at hpartition
  simp only [singletonSmoothMangoldtChartWeight, singletonSmoothChartWeight_at_prime]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change singletonSmoothProfile kappa N n *
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) =
    (singletonSmoothProfile kappa N n *
      ∑ j ∈ Finset.range H,
        Part3.originalDyadicWindow singletonStartsDyadicCutoff (j : ℤ) n) *
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))
  rw [hpartition, mul_one]

/-- The geometric chart expansion is connected to the exact full-carrier
error consumed by the certified starts count. In particular, it neither
replaces the rounded beta coefficient nor removes the coprime mean. -/
theorem compiledSmoothFullVonMangoldtPP_eq_sum_originalCharts
    (kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    compiledSmoothFullVonMangoldtPP kappa epsilon N z tau policy =
      ∑ j ∈ Finset.range (Nat.log 2 (2 * N) + 2),
        ∑ q ∈ P2LowerFiniteCellBetaCompiler.support N (commonCap N)
            (commonPresieve epsilon N) z,
          P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
              (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
            finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
              (singletonSmoothMangoldtChartWeight kappa N j) N q := by
  rw [compiledSmoothFullVonMangoldtPP, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum]
  congr 1
  simp only [finitePrimitiveDiscrepancy_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [singletonSmoothMangoldtWeight_eq_sum_originalCharts kappa N n
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  by_cases hmod : Nat.ModEq q n N
  · by_cases hcop : Nat.Coprime n q
    · simp only [if_pos hmod, if_pos hcop, Finset.sum_sub_distrib, Finset.sum_div]
    · simp only [if_pos hmod, if_neg hcop, zero_div, sub_zero]
  · by_cases hcop : Nat.Coprime n q
    · simp only [if_neg hmod, if_pos hcop, zero_sub, Finset.sum_neg_distrib, Finset.sum_div]
    · simp only [if_neg hmod, if_neg hcop, zero_div, sub_self, Finset.sum_const_zero]

end
end ImbalancedChen.P5OriginalStartsSmoothTail
