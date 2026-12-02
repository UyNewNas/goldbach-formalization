import ImbalancedChen.P5OriginalStartsSmoothDyadicCharts
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Uniform derivatives of the actual normalized singleton starts charts.

The dyadic index varies after the derivative constant is chosen. The
fixed window is supported in [1/2, 2]; on that interval the already proved
scaled derivatives of the actual singleton profile control its ordinary
derivatives after dilation. Outside the interval the actual chart is
locally zero. The original lower-cut supplier pays collar separation.

Target build and dependency evidence are recorded separately.
This module proves smooth chart bounds, not a signed PP or SW estimate.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section

open Filter Set Topology
open scoped Classical BigOperators ContDiff
open P5OriginalU5CausalFinite
  (originalSingletonLowerCut eventually_originalSingletonLowerCut_bounds)

private theorem singletonSmoothChartWeight_zero_of_le
    (kappa : ℝ) (N j : ℕ) {y : ℝ} (hy : y ≤ 1 / 2) :
    singletonSmoothChartWeight kappa N j y = 0 := by
  unfold singletonSmoothChartWeight Part3.originalDyadicWindow singletonStartsDyadicCutoff
  simp only [zpow_zero, div_one]
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - y by linarith only [hy]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - 2 * y by linarith only [hy]),
    sub_self, mul_zero]

private theorem singletonSmoothChartWeight_zero_of_ge
    (kappa : ℝ) (N j : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    singletonSmoothChartWeight kappa N j y = 0 := by
  unfold singletonSmoothChartWeight Part3.originalDyadicWindow singletonStartsDyadicCutoff
  simp only [zpow_zero, div_one]
  rw [Real.smoothTransition.zero_of_nonpos (show 2 - y ≤ 0 by linarith only [hy]),
    Real.smoothTransition.zero_of_nonpos (show 2 - 2 * y ≤ 0 by linarith only [hy]),
    sub_self, mul_zero]

/-- The fixed, concrete window supplies its own compact derivative bound.
The constant is selected without any starts parameter or dyadic scale. -/
private theorem exists_singletonStartsDyadicWindow_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      |iteratedDeriv m (Part3.originalDyadicWindow singletonStartsDyadicCutoff 0) y| ≤ C := by
  have hs : ContDiff ℝ ∞ (Part3.originalDyadicWindow singletonStartsDyadicCutoff 0) :=
    Part3.originalDyadicWindow_contDiff _ singletonStartsDyadicCutoff_contDiff 0
  have hc : Continuous
      (iteratedDeriv m (Part3.originalDyadicWindow singletonStartsDyadicCutoff 0)) :=
    ContDiff.continuous_iteratedDeriv' m
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc : IsCompact (Icc (1 / 2 : ℝ) 2)).exists_bound_of_continuousOn
      hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro y hy
  exact (show |iteratedDeriv m
      (Part3.originalDyadicWindow singletonStartsDyadicCutoff 0) y| ≤ B by
    simpa only [Real.norm_eq_abs] using hB y hy).trans (le_max_left _ _)

/-- All ordinary derivatives of the actual normalized chart are bounded
uniformly in its dyadic index and real argument. The derivative constant
precedes kappa, N, the chart index, and the point. Collar separation is
derived from the original inclusive lower cut, not supplied as a licence. -/
theorem exists_singletonSmoothChartWeight_derivative (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa → kappa < 1 →
      ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, ∀ y : ℝ,
        |iteratedDeriv k (singletonSmoothChartWeight kappa N j) y| ≤
          C * (2 + Real.log (N : ℝ) ^ 7) ^ k := by
  choose A hA hprofile using exists_singletonSmoothProfile_scaled_derivative
  choose D hD hwindow using exists_singletonStartsDyadicWindow_derivative_bound
  let Cf : ℝ := ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ m * A m
  let Cw : ℝ := ∑ m ∈ Finset.range (k + 1), D m
  have hCf : 0 < Cf := by
    apply (hA 0).trans_le
    have hsingle : (2 : ℝ) ^ 0 * A 0 ≤ Cf :=
      Finset.single_le_sum (fun m _ => mul_nonneg (by positivity) (hA m).le)
        (Finset.mem_range.mpr (by omega))
    simpa only [pow_zero, one_mul] using hsingle
  have hCw : 0 < Cw := by
    have hsingle : D 0 ≤ Cw :=
      Finset.single_le_sum (fun m _ => zero_le_one.trans (hD m))
        (Finset.mem_range.mpr (by omega))
    exact zero_lt_one.trans_le ((hD 0).trans hsingle)
  refine ⟨Cf * Cw * (2 : ℝ) ^ k, by positivity, ?_⟩
  intro kappa hkappa hkappa1
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_originalSingletonLowerCut_bounds kappa hkappa hkappa1]
    with N hN hcut
  intro j y
  let R : ℝ := 2 + Real.log (N : ℝ) ^ 7
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [pow_nonneg hlog 7]
  have hsep : 2 * (N : ℝ) ^ (1 - kappa) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hcut.1)
  change |iteratedDeriv k (singletonSmoothChartWeight kappa N j) y| ≤
    (Cf * Cw * (2 : ℝ) ^ k) * R ^ k
  by_cases hylo : y < 1 / 2
  · have heq : singletonSmoothChartWeight kappa N j =ᶠ[𝓝 y]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hylo] with x hx
      exact singletonSmoothChartWeight_zero_of_le kappa N j hx.le
    rw [heq.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, abs_zero]
    positivity
  by_cases hyhi : 2 < y
  · have heq : singletonSmoothChartWeight kappa N j =ᶠ[𝓝 y]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hyhi] with x hx
      exact singletonSmoothChartWeight_zero_of_ge kappa N j hx.le
    rw [heq.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, abs_zero]
    positivity
  have hy : y ∈ Icc (1 / 2 : ℝ) 2 := ⟨le_of_not_gt hylo, le_of_not_gt hyhi⟩
  have hypos : 0 ≤ y := le_trans (by norm_num) hy.1
  let S : ℝ := (2 : ℝ) ^ j
  have hS : 0 < S := by dsimp only [S]; positivity
  let f : ℝ → ℝ := fun x => singletonSmoothProfile kappa N (S * x)
  let w : ℝ → ℝ := Part3.originalDyadicWindow singletonStartsDyadicCutoff 0
  have hf : ContDiff ℝ ∞ f :=
    singletonSmoothProfile_contDiff kappa N |>.comp (contDiff_const.mul contDiff_id)
  have hw : ContDiff ℝ ∞ w :=
    Part3.originalDyadicWindow_contDiff _ singletonStartsDyadicCutoff_contDiff 0
  have hleft (m : ℕ) (hm : m ≤ k) : |iteratedDeriv m f y| ≤ Cf * R ^ m := by
    have hAm : (2 : ℝ) ^ m * A m ≤ Cf :=
      Finset.single_le_sum (fun i _ => mul_nonneg (by positivity) (hA i).le)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))
    have hSy : S ≤ 2 * (S * y) := by
      have hh := mul_le_mul_of_nonneg_left hy.1 hS.le
      linarith only [hh]
    change |iteratedDeriv m (fun x => singletonSmoothProfile kappa N (S * x)) y| ≤ _
    rw [iteratedDeriv_comp_const_mul (singletonSmoothProfile_contDiff kappa N) S,
      abs_mul, abs_pow, abs_of_pos hS]
    calc
      S ^ m * |iteratedDeriv m (singletonSmoothProfile kappa N) (S * y)| ≤
          (2 * (S * y)) ^ m *
            |iteratedDeriv m (singletonSmoothProfile kappa N) (S * y)| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS.le hSy m) (abs_nonneg _)
      _ = (2 : ℝ) ^ m * ((S * y) ^ m *
          |iteratedDeriv m (singletonSmoothProfile kappa N) (S * y)|) := by
        rw [mul_pow]
        ring
      _ ≤ (2 : ℝ) ^ m * (A m * R ^ m) :=
        mul_le_mul_of_nonneg_left
          (hprofile m kappa N hN hsep (S * y) (mul_nonneg hS.le hypos)) (by positivity)
      _ = ((2 : ℝ) ^ m * A m) * R ^ m := by ring
      _ ≤ Cf * R ^ m := mul_le_mul_of_nonneg_right hAm (pow_nonneg (zero_le_one.trans hR) m)
  have hright (m : ℕ) (hm : m ≤ k) : |iteratedDeriv m w y| ≤ Cw * R ^ m := by
    have hDm : D m ≤ Cw :=
      Finset.single_le_sum (fun i _ => zero_le_one.trans (hD i))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))
    calc
      |iteratedDeriv m w y| ≤ D m := hwindow m y hy
      _ ≤ Cw := hDm
      _ = Cw * 1 := (mul_one _).symm
      _ ≤ Cw * R ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hCw.le
  have hmul := P4B.abs_iteratedDeriv_two_mul_le k f w hf hw y R Cf Cw
    (zero_le_one.trans hR) hCf.le hCw.le hleft hright
  change |iteratedDeriv k (fun x => f x * w x) y| ≤ _
  exact hmul.trans_eq (by rw [mul_pow]; ring)

end

end ImbalancedChen.P5OriginalStartsSmoothTail
