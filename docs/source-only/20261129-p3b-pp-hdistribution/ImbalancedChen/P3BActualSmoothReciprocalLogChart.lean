import ImbalancedChen.P3BActualSmoothChartEuler

/-!
# Reciprocal group logarithms on the centered smooth chart

The reciprocal uses a global smooth extension of the inverse near its
positive plateau. The physical profile inherits the fixed support of the two
logarithmic windows.
-/

namespace ImbalancedChen.P3BActualSmoothReciprocalLogChart

noncomputable section
open scoped BigOperators ContDiff
open Set Part3 P4B P3BActualSmoothChartPartition P3BActualSmoothChartEuler

private def reciprocalGate (v : ℝ) : ℝ :=
  smoothGateUpperStep (1 / 4) (v - 1 / 2)

private def reciprocalDenominator (v : ℝ) : ℝ :=
  reciprocalGate v * v + (1 - reciprocalGate v)

private theorem reciprocalDenominator_pos (v : ℝ) : 0 < reciprocalDenominator v := by
  have hgate : 0 ≤ reciprocalGate v ∧ reciprocalGate v ≤ 1 :=
    smoothGateUpperStep_bounds _ _
  by_cases hv : v ≤ 1 / 4
  · have hzero : reciprocalGate v = 0 :=
      smoothGateUpperStep_eq_zero (by norm_num) (by linarith)
    simp [reciprocalDenominator, hzero]
  · have hvpos : 0 < v := by linarith
    by_cases hzero : reciprocalGate v = 0
    · simp [reciprocalDenominator, hzero]
    · have hpos := mul_pos (lt_of_le_of_ne hgate.1 (Ne.symm hzero)) hvpos
      exact add_pos_of_pos_of_nonneg hpos (sub_nonneg.mpr hgate.2)

/-- Smooth extension of the reciprocal on the closed interval `[1/2, ∞)`. -/
def safeReciprocal (v : ℝ) : ℝ := (reciprocalDenominator v)⁻¹

theorem contDiff_safeReciprocal : ContDiff ℝ ∞ safeReciprocal := by
  have hgate : ContDiff ℝ ∞ reciprocalGate :=
    (contDiff_smoothGateUpperStep (1 / 4)).comp (contDiff_id.sub contDiff_const)
  have hden : ContDiff ℝ ∞ reciprocalDenominator :=
    (hgate.mul contDiff_id).add (contDiff_const.sub hgate)
  exact hden.inv (fun v => (reciprocalDenominator_pos v).ne')

theorem safeReciprocal_eq_inv {v : ℝ} (hv : 1 / 2 ≤ v) : safeReciprocal v = v⁻¹ := by
  have hgate : reciprocalGate v = 1 :=
    smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hv)
  simp [safeReciprocal, reciprocalDenominator, hgate]

/-- Reciprocal in a centered coordinate with base logarithm `r`. -/
def reciprocalLogFactor (r z : ℝ) : ℝ := r⁻¹ * safeReciprocal (1 + r⁻¹ * z)

theorem reciprocalLogFactor_eq_inv {r z : ℝ} (hr : 2 ≤ r) (hz : -1 ≤ z) :
    reciprocalLogFactor r z = (r + z)⁻¹ := by
  have hrpos : 0 < r := by linarith
  have hinv : r⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hrpos (by norm_num)).mpr hr
  have hmul : 0 ≤ r⁻¹ * (z + 1) := mul_nonneg (inv_nonneg.mpr hrpos.le) (by linarith)
  have harg : (1 / 2 : ℝ) ≤ 1 + r⁻¹ * z := by
    norm_num at hinv
    rw [mul_add, mul_one] at hmul
    linarith only [hinv, hmul]
  have hshift : r + z = r * (1 + r⁻¹ * z) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
  rw [reciprocalLogFactor, safeReciprocal_eq_inv harg, hshift, mul_inv_rev, mul_comm]

/-- The fixed box in the two centered coordinates. -/
def centeredBox : Set (Fin 2 → ℝ) :=
  Icc (fun _ => Real.log (1 / 2)) (fun _ => Real.log 2)

theorem isCompact_centeredBox : IsCompact centeredBox := isCompact_Icc

theorem tsupport_centeredChart_subset_centeredBox
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    tsupport (centeredChart b kappa width N j) ⊆ centeredBox := by
  apply closure_minimal _ (show IsClosed centeredBox from isClosed_Icc)
  intro z hz
  change centeredChart b kappa width N j z ≠ 0 at hz
  have hprod : (∏ i, originalDyadicWindow dyadicCutoff 0 (Real.exp (z i))) ≠ 0 := by
    intro hzero
    exact hz (by simp [centeredChart, logWindows, hzero])
  have hw (i : Fin 2) := originalDyadicWindow_support dyadicCutoff 0 (Real.exp (z i))
    (fun s hs => smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
    (fun s hs => smoothGateUpperStep_eq_zero (by norm_num) (by linarith))
    (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i))
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h : (1 / 2 : ℝ) < Real.exp (z i) := by
      simpa only [zpow_zero, div_one] using (hw i).1
    exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h).le
  · have h : Real.exp (z i) < 2 := by
      simpa only [zpow_zero, div_one] using (hw i).2
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h).le

/-- Actual centered chart with the two reciprocal group logarithms. -/
def centeredReciprocalLogChart (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (z : Fin 2 → ℝ) : ℝ :=
  centeredChart b kappa width N j z *
    (reciprocalLogFactor (Real.log ((2 : ℝ) ^ j 0)) (z 0) *
      reciprocalLogFactor (Real.log ((2 : ℝ) ^ j 1)) (z 1))

theorem tsupport_centeredReciprocalLogChart_subset_centeredBox
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    tsupport (centeredReciprocalLogChart b kappa width N j) ⊆ centeredBox :=
  tsupport_mul_subset_left.trans (tsupport_centeredChart_subset_centeredBox b kappa width N j)

theorem hasCompactSupport_centeredReciprocalLogChart
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    HasCompactSupport (centeredReciprocalLogChart b kappa width N j) :=
  isCompact_centeredBox.of_isClosed_subset isClosed_closure
    (tsupport_centeredReciprocalLogChart_subset_centeredBox b kappa width N j)

theorem contDiff_centeredChart
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    ContDiff ℝ ∞ (centeredChart b kappa width N j) := by
  let R : Fin 2 → ℝ := fun i => (2 : ℝ) ^ j i
  have hpos : R ∈ positivePrimeOrthant := fun _ => by positivity
  have hphysical : ContDiff ℝ ∞ (smoothPrimeEulerChart b N
      (manuscriptHalfProductCutoff kappa N) width R) := by
    have heq : smoothPrimeEulerChart b N (manuscriptHalfProductCutoff kappa N) width R =
        fun z => smoothPhysicalProfile b N (manuscriptHalfProductCutoff kappa N) width
          (primeEulerLogAffine N R z) := by
      funext z
      exact smoothPrimeEulerChart_eq_physicalProfile b N _ width hpos z
    rw [heq]
    apply (contDiff_smoothPhysicalProfile b N _ width).comp
    exact contDiff_const.add (contDiff_id.const_smul _)
  have hcutoff : ContDiff ℝ ∞ dyadicCutoff :=
    (contDiff_smoothGateUpperStep 1).comp (contDiff_const.sub contDiff_id)
  have hwindow (i : Fin 2) : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ =>
      originalDyadicWindow dyadicCutoff 0 (Real.exp (z i))) :=
    (originalDyadicWindow_contDiff dyadicCutoff hcutoff 0).comp
      (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ i))
  have hw : ContDiff ℝ ∞ logWindows := by
    have heq : logWindows = fun z =>
        originalDyadicWindow dyadicCutoff 0 (Real.exp (z 0)) *
          originalDyadicWindow dyadicCutoff 0 (Real.exp (z 1)) := by
      funext z
      exact Fin.prod_univ_two _
    rw [heq]
    exact (hwindow 0).mul (hwindow 1)
  exact hphysical.mul hw

theorem contDiff_centeredReciprocalLogChart
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    ContDiff ℝ ∞ (centeredReciprocalLogChart b kappa width N j) := by
  let R : Fin 2 → ℝ := fun i => (2 : ℝ) ^ j i
  have hf (i : Fin 2) : ContDiff ℝ ∞
      (fun z : Fin 2 → ℝ => reciprocalLogFactor (Real.log (R i)) (z i)) := by
    exact contDiff_const.mul (contDiff_safeReciprocal.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))))
  exact (contDiff_centeredChart b kappa width N j).mul ((hf 0).mul (hf 1))

/-- At positive integer tuples the two added factors are exactly the inverses
of the actual group logarithms whenever both base logarithms are at least two. -/
theorem centeredReciprocalLogChart_eq_chartWeight_div_logs
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (t : Fin 2 → Fin (N + 1)) (ht : ∀ i, 0 < (t i).val)
    (hr : ∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) :
    centeredReciprocalLogChart b kappa width N j
        (fun i => Real.log (((t i).val : ℝ) / (2 : ℝ) ^ j i)) =
      chartWeight b kappa width N j t /
        (Real.log ((t 0).val : ℝ) * Real.log ((t 1).val : ℝ)) := by
  let z : Fin 2 → ℝ := fun i => Real.log (((t i).val : ℝ) / (2 : ℝ) ^ j i)
  have heq : centeredChart b kappa width N j z = chartWeight b kappa width N j t :=
    centeredChart_eq_chartWeight b kappa width N j t ht
  change centeredReciprocalLogChart b kappa width N j z = _
  by_cases hzero : chartWeight b kappa width N j t = 0
  · simp [centeredReciprocalLogChart, heq, hzero]
  have hs : z ∈ tsupport (centeredChart b kappa width N j) := by
    apply subset_closure
    change centeredChart b kappa width N j z ≠ 0
    rw [heq]
    exact hzero
  have hbox := tsupport_centeredChart_subset_centeredBox b kappa width N j hs
  have hlo : -1 ≤ Real.log (1 / 2 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hfactor (i : Fin 2) : reciprocalLogFactor (Real.log ((2 : ℝ) ^ j i)) (z i) =
      (Real.log ((t i).val : ℝ))⁻¹ := by
    rw [reciprocalLogFactor_eq_inv (hr i) (hlo.trans (hbox.1 i))]
    congr 1
    change Real.log ((2 : ℝ) ^ j i) + Real.log (((t i).val : ℝ) / (2 : ℝ) ^ j i) = _
    rw [Real.log_div (by exact_mod_cast (ht i).ne') (by positivity)]
    ring
  rw [centeredReciprocalLogChart, heq, hfactor 0, hfactor 1, div_eq_mul_inv, mul_inv_rev]
  rw [mul_comm ((Real.log ((t 1).val : ℝ))⁻¹)]

end
end ImbalancedChen.P3BActualSmoothReciprocalLogChart
