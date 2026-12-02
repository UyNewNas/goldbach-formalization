import ImbalancedChen.Part3ActualExceptionalLiteralK
import ImbalancedChen.Part3PrescribedNegativeKExchange
import ImbalancedChen.Part3OriginalFullModulusTestJets

/-! Uniform exceptional K payment for the same original compact test
in the B15 opposite-sign Kuznetsov expansion. -/

namespace ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202
noncomputable section
open Set MeasureTheory
open ActualExceptionalLiteralK20261202 ActualOppositeBesselTransform20261112
open ActualOppositeBruhatCoordinates20261112 ComplexOrderKBridgeSourceOnly
open OriginalFullModulusTestJets20261102 (spectralTest_tsupport_strict)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest spectralMode chi chiBump norm_e)

def transformBudget (Y : ℝ) : ℝ :=
  8160 * (2 : ℝ) ^ theta * (16 : ℝ) ^ theta * logBudget (Y / 16) / (1 + Y)

theorem transformBudget_nonneg {Y : ℝ} (hY : 0 < Y) :
    0 ≤ transformBudget Y := by
  have h := logBudget_pos (Y / 16)
  unfold transformBudget
  positivity

private theorem spectralTest_norm_le_one (ell : D4 → ℤ) (Y q : ℝ) :
    ‖spectralTest ell Y q‖ ≤ 1 := by
  have hn : 0 ≤ chi (q / Y) := chiBump.nonneg
  have hu : chi (q / Y) ≤ 1 := chiBump.le_one
  simpa only [spectralTest, spectralMode, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_e, mul_one, abs_of_nonneg hn] using hu

/-- The unchanged positive measure and interval of the original negative
K transform give the uniform physical support price. The argument of K
is twice the native order in `kTransform`. -/
theorem literal_exceptional_transform_le_region (ell : D4 → ℤ) {Y alpha : ℝ}
    (hY : 0 < Y) (ha : |alpha| ≤ theta) :
    ‖kTransform ((alpha : ℂ) / 2) (spectralTest ell Y)‖ ≤ 255 * kernelBudget (Y / 16) alpha := by
  let lo := Y / 16
  let r := Icc lo (16 * Y)
  let f (q : ℝ) := complexOrderK (alpha : ℂ) q * spectralTest ell Y q / (q : ℂ)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hrpos : r ⊆ Ioi (0 : ℝ) := fun _ hq => hlo.trans_le hq.1
  have hs (q : ℝ) (hq : q ∉ r) : f q = 0 := by
    have hz : spectralTest ell Y q = 0 := by
      by_contra hne
      obtain ⟨hl, hu⟩ := spectralTest_tsupport_strict ell hY (subset_tsupport _ hne)
      exact hq ⟨hl.le, hu.le⟩
    simp [f, hz]
  have hkr : kTransform ((alpha : ℂ) / 2) (spectralTest ell Y) = ∫ q in r, f q := by
    unfold kTransform posMeasure
    rw [show (2 : ℂ) * ((alpha : ℂ) / 2) = (alpha : ℂ) by ring]
    change (∫ q in Ioi (0 : ℝ), f q) = ∫ q in r, f q
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => hs q (fun hr => hq (hrpos hr))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have hbound (q : ℝ) (hq : q ∈ r) : ‖f q‖ ≤ kernelBudget lo alpha / lo := by
    have hqpos : 0 < q := hrpos hq
    have H := (literalK_global_budget hqpos ha).trans (kernelBudget_antitone hlo hq.1 alpha)
    simp only [f, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
    apply (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (spectralTest_norm_le_one ell Y q)
      (norm_nonneg _)).trans (by simpa only [mul_one] using H)) hqpos.le).trans
    exact div_le_div_of_nonneg_left (kernelBudget_nonneg hlo alpha) hlo hq.1
  have hr : (volume : Measure ℝ).real r = 255 * lo := by
    change (volume : Measure ℝ).real (Icc lo (16 * Y)) = _
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
    · dsimp [lo]; ring
    · dsimp [lo]; linarith only [hY]
  rw [hkr]
  calc
    _ ≤ (kernelBudget lo alpha / lo) * (volume : Measure ℝ).real r :=
      norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hbound
    _ = _ := by rw [hr]; field_simp [hlo.ne']; ring

theorem region_budget_le_canonical {Y alpha : ℝ}
    (hY : 0 < Y) (halpha : |alpha| ≤ theta) :
    255 * kernelBudget (Y / 16) alpha ≤
      transformBudget Y * (1 + 1 / Y) ^ |alpha| := by
  have hp : (1 + 1 / (Y / 16)) ^ |alpha| ≤
      (16 : ℝ) ^ theta * (1 + 1 / Y) ^ |alpha| := by
    have hbase : 1 + 1 / (Y / 16) ≤ 16 * (1 + 1 / Y) := by
      have he : 1 / (Y / 16) = 16 / Y := by field_simp
      rw [he, show 16 / Y = 16 * (1 / Y) by ring]
      linarith
    calc
      _ ≤ (16 * (1 + 1 / Y)) ^ |alpha| :=
        Real.rpow_le_rpow (by positivity) hbase (abs_nonneg _)
      _ = (16 : ℝ) ^ |alpha| * (1 + 1 / Y) ^ |alpha| :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (16 : ℝ) ^ theta * (1 + 1 / Y) ^ |alpha| :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) halpha)
          (Real.rpow_nonneg (by positivity) _)
  have hlog : 0 ≤ logBudget (Y / 16) := (logBudget_pos _).le
  have hnum : 0 ≤ 255 * (2 * (2 : ℝ) ^ theta * logBudget (Y / 16) *
      ((16 : ℝ) ^ theta * (1 + 1 / Y) ^ |alpha|)) := by positivity
  unfold kernelBudget transformBudget
  calc
    _ = (255 * (2 * (2 : ℝ) ^ theta * logBudget (Y / 16) *
        (1 + 1 / (Y / 16)) ^ |alpha|)) / (1 + Y / 16) := by ring
    _ ≤ (255 * (2 * (2 : ℝ) ^ theta * logBudget (Y / 16) *
        ((16 : ℝ) ^ theta * (1 + 1 / Y) ^ |alpha|))) / (1 + Y / 16) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num)
    _ ≤ (16 * (255 * (2 * (2 : ℝ) ^ theta * logBudget (Y / 16) *
        ((16 : ℝ) ^ theta * (1 + 1 / Y) ^ |alpha|)))) / (1 + Y) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg hnum (by norm_num : (0 : ℝ) ≤ 15)]
    _ = _ := by ring

/-- The actual exceptional transform, uniformly through zero native order
and all original physical scales. -/
theorem literal_exceptional_transform_le_power (ell : D4 → ℤ) {Y alpha : ℝ}
    (hY : 0 < Y) (ha : |alpha| ≤ theta) :
    ‖kTransform ((alpha : ℂ) / 2) (spectralTest ell Y)‖ ≤
      transformBudget Y * (1 + 1 / Y) ^ |alpha| :=
  (literal_exceptional_transform_le_region ell hY ha).trans (region_budget_le_canonical hY ha)

end
end ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202
