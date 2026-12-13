import ImbalancedChen.P5ZU1011V4NativeFallbackMean

/-! F086 V4: same-family unsifted mass entrance to the original positive
product proposition. This does not assume or prove prime-complement
distribution. SOURCE_ONLY pending strict compilation and kernel replay. -/
namespace ImbalancedChen.P5Z.U1011V4NativeFallbackMean
noncomputable section
open Filter Topology Classical
open scoped BigOperators
open U1011OriginalSixteenJointNativeCompiler (fallbackTuples)
open U1011OriginalPairedFixedMaskHarmonic (outerUnion)
open U1011OriginalPairedRowPrimeTests (nativeMask Row)
open U1011V4FixedCellPrimeTests
open U1011V4FallbackGeometry (fallbackTuples_subset_joint)
open P5U1011JointOverlap

def actualFallbackUnsifted (n : ℕ) (S : Finset Row) (N : ℕ) : ℝ :=
  (unsiftedNonunitLabels N
    (fallbackTuples n N (nativeMask (outerUnion S) N))).card

theorem eventually_actualFallbackUnsifted_upper (n : ℕ) (S : Finset Row)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      actualFallbackUnsifted n S N ≤
        ((N : ℝ) / Real.log N) * (tagZeroBoxIntegral n S roughLogKernel + ε) := by
  have hm := tendsto_native_fallback_roughTotientMean n S
  have hlt : tagZeroBoxIntegral n S roughLogKernel <
      tagZeroBoxIntegral n S roughLogKernel + ε / 2 := by linarith
  filter_upwards [eventually_unsifted_mass_le_totientMean (ε/2) (half_pos hε),
    hm.eventually (gt_mem_nhds hlt), eventually_gt_atTop (1 : ℕ)] with N hu hmN hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hscale : 0 ≤ (N : ℝ) / Real.log N :=
    div_nonneg (Nat.cast_nonneg N) (Real.log_pos hn).le
  unfold actualFallbackUnsifted
  exact (hu _ _ (fallbackTuples_subset_joint n N _)).trans
    (mul_le_mul_of_nonneg_left (by linarith [hmN.le]) hscale)

theorem eventually_actualFallbackUnsifted_normalized (n : ℕ) (S : Finset Row)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ) / (N : ℝ)) * actualFallbackUnsifted n S N ≤
        tagZeroBoxIntegral n S roughLogKernel + ε := by
  filter_upwards [eventually_actualFallbackUnsifted_upper n S ε hε,
    eventually_gt_atTop (1 : ℕ)] with N hu hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  calc
    _ ≤ (Real.log (N : ℝ) / (N : ℝ)) *
      (((N : ℝ) / Real.log N) * (tagZeroBoxIntegral n S roughLogKernel + ε)) :=
      mul_le_mul_of_nonneg_left hu (div_nonneg hl.le hn0.le)
    _ = _ := by field_simp [hn0.ne',hl.ne']

end
end ImbalancedChen.P5Z.U1011V4NativeFallbackMean
