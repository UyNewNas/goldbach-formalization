import ImbalancedChen.Part3OriginalDyadicChartPartition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! F086: the original PP source has rank one for U10/U11. The three
W modulus factors remain in Q and rho. Do not apply the source trim or
Lambda/log replacement to the modulus factors. -/
namespace ImbalancedChen.P5Z.U1011SingletonPrimeTrimCharts
noncomputable section
open Classical
open scoped BigOperators ContDiff
open Part3

def nativeCutoff (x : ℝ) : ℝ := Real.smoothTransition (2-x)

def primeTrim (N : ℕ) (κ₀ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition (x / (N : ℝ) ^ (1-κ₀) - 1)

theorem primeTrim_contDiff (N : ℕ) (κ₀ : ℝ) :
    ContDiff ℝ ∞ (primeTrim N κ₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

theorem primeTrim_residual_zero {N : ℕ} {κ₀ x : ℝ} (hN : 0 < N)
    (hx : 2 * (N : ℝ) ^ (1-κ₀) ≤ x) :
    1 - primeTrim N κ₀ x = 0 := by
  have hT : 0 < (N : ℝ) ^ (1-κ₀) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have h := (le_div_iff₀ hT).2 hx
  unfold primeTrim
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x / (N : ℝ) ^ (1-κ₀)-1)]
  norm_num

/-- Exact trim and original chart decomposition at rank one, with the same
Q, rho and primitive mean on every term. The residual remains explicit.
The chart index range is independent of the modulus and includes the
inclusive prime cap N. The actual native singletonWeight of 1 is
definitionally fun _ => 1. -/
theorem singletonPP_eq_trim_charts_add_residual
    (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) (κ₀ : ℝ) :
    primeProductSignedError 1 N N Q rho (fun _ => 1) =
      (∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
        primeProductSignedError 1 N N Q rho
          (fun p => primeTrim N κ₀ (labelledProduct p : ℝ) *
            originalDyadicChartWeight nativeCutoff 0 j p)) +
        primeProductSignedError 1 N N Q rho
          (fun p => 1 - primeTrim N κ₀ (labelledProduct p : ℝ)) := by
  have hsplit : primeProductSignedError 1 N N Q rho (fun _ => 1) =
      primeProductSignedError 1 N N Q rho
        (fun p => primeTrim N κ₀ (labelledProduct p : ℝ)) +
      primeProductSignedError 1 N N Q rho
        (fun p => 1 - primeTrim N κ₀ (labelledProduct p : ℝ)) := by
    unfold primeProductSignedError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hsplit]
  congr 1
  apply primeProductSignedError_eq_sum_originalDyadicCharts
  · intro s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro p hp _ i
    have hprime := (Finset.mem_filter.mp hp).2 i
    have hi : (1 : ℝ) ≤ (p i).val := by exact_mod_cast hprime.one_le
    norm_num
    linarith only [hi]
  · intro p hp _ i
    have hindex : (0 : ℤ) - 1 + ((Nat.log 2 N + 2 : ℕ) : ℤ) =
        ((Nat.log 2 N + 1 : ℕ) : ℤ) := by omega
    rw [hindex, zpow_natCast, div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_lt_succ (p i).isLt).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N).le

end
end ImbalancedChen.P5Z.U1011SingletonPrimeTrimCharts
