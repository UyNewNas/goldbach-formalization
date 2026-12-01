import ImbalancedChen.P5OriginalStartsSmoothDerivativeBudget
import ImbalancedChen.Part3OriginalDyadicChartPartition

/-!
The original labelled singleton chart expansion of the actual lower
starts tail. Each term keeps the full beta-attached physical modulus
and the exact coprime mean.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter
open scoped Classical BigOperators ContDiff Topology
open P5OriginalStartsCommonBetaCount P5OriginalStartsClassicalTail P5S1SingletonPP

/-- One smooth decreasing cutoff for the original dyadic partition. -/
def singletonStartsDyadicCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

theorem singletonStartsDyadicCutoff_contDiff :
    ContDiff ℝ ∞ singletonStartsDyadicCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem singletonStartsDyadicCutoff_eq_one (x : ℝ) (hx : x ≤ 1) :
    singletonStartsDyadicCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem singletonStartsDyadicCutoff_eq_zero (x : ℝ) (hx : 2 ≤ x) :
    singletonStartsDyadicCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The actual starts weight in the normalized variable p / 2^j. -/
def singletonSmoothChartWeight (kappa : ℝ) (N j : ℕ) (y : ℝ) : ℝ :=
  singletonSmoothProfile kappa N ((2 : ℝ) ^ j * y) *
    Part3.originalDyadicWindow singletonStartsDyadicCutoff 0 y

theorem singletonSmoothChartWeight_contDiff (kappa : ℝ) (N j : ℕ) :
    ContDiff ℝ ∞ (singletonSmoothChartWeight kappa N j) :=
  (singletonSmoothProfile_contDiff kappa N |>.comp (contDiff_const.mul contDiff_id)).mul
    (Part3.originalDyadicWindow_contDiff _ singletonStartsDyadicCutoff_contDiff 0)

theorem singletonSmoothChartWeight_nonneg (kappa : ℝ) (N j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ singletonSmoothChartWeight kappa N j y :=
  mul_nonneg (singletonSmoothProfile_bounds kappa N _).1
    (Part3.originalDyadicWindow_nonneg _ (fun _ _ h =>
      Real.smoothTransition.monotone (sub_le_sub_left h 2)) 0 hy)

theorem singletonSmoothChartWeight_at_prime (kappa : ℝ) (N j : ℕ) (x : ℝ) :
    singletonSmoothChartWeight kappa N j (x / (2 : ℝ) ^ j) =
      singletonSmoothProfile kappa N x *
        Part3.originalDyadicWindow singletonStartsDyadicCutoff (j : ℤ) x := by
  have hscale : (2 : ℝ) ^ j * (x / (2 : ℝ) ^ j) = x := by
    field_simp
  have hwin : 2 * (x / (2 : ℝ) ^ j) = 2 * x / (2 : ℝ) ^ j := by ring
  simp only [singletonSmoothChartWeight, Part3.originalDyadicWindow, zpow_zero,
    zpow_natCast, div_one, hscale, hwin]

/-- Exact chart identity on the complete physical moduli and the same
beta-attached rho. The chart count is a function of N alone. -/
theorem compiledSmoothTailPP_eq_sum_originalCharts
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    compiledSmoothTailPP B kappa epsilon N z tau policy =
      ∑ j ∈ Finset.range (Nat.log 2 (2 * N) + 2),
        Part3.primeProductSignedError 1 (2 * N) N
          (compiledTailModuli B epsilon N z tau policy)
          (P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
            (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N))
          (singletonWeight (2 * N)
            (fun p => singletonSmoothChartWeight kappa N j ((p : ℝ) / (2 : ℝ) ^ j))) := by
  let H := Nat.log 2 (2 * N) + 2
  let Q := compiledTailModuli B epsilon N z tau policy
  let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  let W := singletonWeight (2 * N) (singletonSmoothWeight kappa N)
  have hlo (t : Fin 1 → Fin (2 * N + 1))
      (ht : t ∈ Part3.labelledPrimeTuples 1 (2 * N)) (_hW : W t ≠ 0) (i : Fin 1) :
      2 ≤ ((t i).val : ℝ) / (2 : ℝ) ^ ((0 : ℤ) - 1) := by
    have hp := (Finset.mem_filter.mp ht).2 i
    have hi : (1 : ℝ) ≤ (t i).val := by exact_mod_cast hp.one_le
    norm_num
    linarith only [hi]
  have hhi (t : Fin 1 → Fin (2 * N + 1))
      (_ht : t ∈ Part3.labelledPrimeTuples 1 (2 * N)) (_hW : W t ≠ 0) (i : Fin 1) :
      ((t i).val : ℝ) / (2 : ℝ) ^ ((0 : ℤ) - 1 + (H : ℤ)) ≤ 1 := by
    have hindex : (0 : ℤ) - 1 + (H : ℤ) = ((Nat.log 2 (2 * N) + 1 : ℕ) : ℤ) := by
      dsimp only [H]
      omega
    rw [hindex, zpow_natCast, div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_lt_succ (t i).isLt).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (2 * N)).le
  change Part3.primeProductSignedError 1 (2 * N) N Q rho W = _
  rw [Part3.primeProductSignedError_eq_sum_originalDyadicCharts 1 (2 * N) N Q rho W
    singletonStartsDyadicCutoff 0 H singletonStartsDyadicCutoff_eq_one
    singletonStartsDyadicCutoff_eq_zero hlo hhi]
  refine Finset.sum_bij (fun j _ => j 0) ?_ ?_ ?_ ?_
  · intro j hj
    exact Fintype.mem_piFinset.mp hj 0
  · intro j _ k _ he
    funext i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using he
  · intro j hj
    exact ⟨fun _ => j, Fintype.mem_piFinset.mpr fun _ => hj, rfl⟩
  · intro j _
    congr 1
    funext t
    simp only [Part3.originalDyadicChartWeight, Fin.prod_univ_one, zero_add, W,
      singletonWeight, singletonSmoothWeight, singletonSmoothChartWeight_at_prime]

/-- The nonzero chart uses its own compact normalized interval and stays
within the original positive-power range of prime scales. -/
theorem singletonSmoothChartWeight_actual_support (kappa : ℝ) (N j : ℕ) (hN : 2 ≤ N)
    {x : ℝ} (hxcap : x ≤ (2 : ℝ) * N)
    (hx : singletonSmoothChartWeight kappa N j (x / (2 : ℝ) ^ j) ≠ 0) :
    (1 / 2 < x / (2 : ℝ) ^ j ∧ x / (2 : ℝ) ^ j < 2) ∧
      ((N : ℝ) ^ (1 - kappa) / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 4 * N) := by
  rw [singletonSmoothChartWeight_at_prime] at hx
  have hleft := (singletonSmoothProfile_nonzero_support kappa hN
    (left_ne_zero_of_mul hx)).1
  have hwin := Part3.originalDyadicWindow_support singletonStartsDyadicCutoff (j : ℤ) x
    singletonStartsDyadicCutoff_eq_one singletonStartsDyadicCutoff_eq_zero
    (right_ne_zero_of_mul hx)
  rw [zpow_natCast] at hwin
  have hR : 0 < (2 : ℝ) ^ j := by positivity
  have hp1 := (div_lt_iff₀ hR).mp hwin.2
  have hp2 := (lt_div_iff₀ hR).mp hwin.1
  exact ⟨hwin, by linarith only [hleft, hp1], by linarith only [hp2, hxcap]⟩

end
end ImbalancedChen.P5OriginalStartsSmoothTail
