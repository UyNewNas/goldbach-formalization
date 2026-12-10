import ImbalancedChen.P5ZU1011SameRhoCompleteScaleFactors
import ImbalancedChen.P5ZU1011OriginalW16ActiveNativeFactors

/-! F086 S1: the W16 companion of the existing original15 complete-scale
factor supplier. Use the actual active mark and fixed native cell, with the
same common kappa and original trim interval. This is pointwise factor
geometry, NOT a separated tensor coefficient or a PP estimate. -/
namespace ImbalancedChen.P5Z.U1011SameRhoWCompleteScaleFactors

noncomputable section
open Classical Filter
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalFifteenNativeGridCells P5U1011JointOverlap
open U1011OriginalSixteenStaticNativeCompiler (ownerBox selectedPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapCommonSmallParameters (kappaMax)
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoCompleteScaleFactors

theorem exists_sameSigma_W_local_factors_threshold
    (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    {c kappa kappa0 : ℝ} (hc : 0 < c) (hk0 : 0 < kappa)
    (hk : kappa ≤ (kappaMax n eta : ℝ)) (ht0 : 0 < kappa0)
    (ht : kappa0 < kappa / (4 * (1 + kappa))) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ (E : ℕ × ℕ → Prop) (m : Mark), m ∈ marks n N eta E →
      selectedPolicy n N m.1 = wPolicy → ∀ x : ℝ,
      c * (N : ℝ) ^ (1 - kappa0) ≤ x → ∀ A : ℝ,
      (N : ℝ) ^ kappa ≤ A → A ≤ (N : ℝ) ^ (1 / 3 - kappa / 2) →
      let abc := U1011OriginalW16ActiveNativeFactors.completedFactors
        (ownerBox n N m.1) eta N m.1 A m.2
      abc.1 * abc.2.1 * abc.2.2 = modulus m ∧ (abc.1 : ℝ) ≤ A ∧
        A ^ 2 * (abc.2.1 : ℝ) * (abc.2.2 : ℝ) ^ 2 ≤ x ^ (1 - kappa) ∧
        (N : ℝ) ^ (7 / 32 : ℝ) * A * (abc.1 : ℝ) *
          (abc.2.1 : ℝ) ^ 5 * (abc.2.2 : ℝ) ^ 2 ≤ x ^ (2 - kappa) ∧
        (A * (abc.2.2 : ℝ) / (abc.2.1 : ℝ)) ^ (7 / 16 : ℝ) * A * (abc.1 : ℝ) *
          (abc.2.1 : ℝ) ^ 5 * (abc.2.2 : ℝ) ^ 2 ≤ x ^ (2 - kappa / 2) := by
  have hmax : (kappaMax n eta : ℝ) ≤ 1 / 8 := by
    have h : (kappaMax n eta : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_eighth n eta)
    norm_num at h
    exact h
  obtain ⟨N0, hN0, hpay⟩ := exists_three_monomial_threshold hc hk0 (hk.trans hmax) ht0 ht
  refine ⟨N0, hN0, ?_⟩
  intro N hN E m hm hp x hlow A hAlo hAhi
  have hNN : 1 < N := lt_of_lt_of_le (by omega : 1 < N0) hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast hNN
  obtain ⟨htuple, hrow⟩ := Finset.mem_sigma.mp hm
  obtain ⟨_, hd⟩ := Finset.mem_filter.mp hrow
  obtain ⟨hsource, htag⟩ := Finset.mem_filter.mp htuple
  let B := ownerBox n N m.1
  have hcert := (boxPolicy_certificate B htag).2
  change wholeBoxEligibleTest (selectedPolicy n N m.1) B = true at hcert
  rw [hp] at hcert
  have hgeometry := owner_mem n
    (U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hNN hsource)
  have hbox : coordinates N m.1 ∈ B.region := cell_subset_closed_box n _ hgeometry
  change rowCoefficient (selectedPolicy n N m.1) B eta N m.2 ≠ 0 at hd
  rw [hp] at hd
  have hwactivity := U1011OriginalW16ActiveNativeFactors.compiled_W_activity B eta hd
  have hkcell :=
    (U1011OriginalSixteenNearCapCommonSmallParameters.actual_selected_common_bounds
      eta htag hk0 hk).2.1
  change kappa ≤ (U1011OriginalSixteenNearCapBoxProfiles.delta
    (selectedPolicy n N m.1) B eta : ℝ) / 64 at hkcell
  rw [hp] at hkcell
  have hkW : kappa ≤ (U1011OriginalW16NearCapNative.delta B eta : ℝ) / 64 := by
    simpa only [U1011OriginalSixteenNearCapBoxProfiles.delta,
      U1011OriginalSixteenNearCapBoxProfiles.G, U1011OriginalW16NearCapNative.delta,
      wPolicy, show ¬ (15 : ℕ) < 15 by omega, if_false] using hkcell
  have hkW' : kappa ≤ (U1011OriginalW16NearCapNative.delta B eta : ℝ) := by linarith
  have hA : 1 ≤ A := (Real.one_le_rpow hNr.le hk0.le).trans hAlo
  have hAup : A ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hAhi.trans
    (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))
  obtain ⟨hprod, ha, hb, hdpos, hleft, hmono⟩ :=
    U1011OriginalW16ActiveNativeFactors.active_native_monomials hNN hsource B eta heta
      (gridBox_valid n _) (gridBox_lower_positive n _ 3) hcert hbox hwactivity A hA hAup
  obtain ⟨h1, h2, h3⟩ := hmono kappa hk0.le hkW'
  obtain ⟨hp1, hp2, hp3⟩ := hpay N hN x hlow
  let abc := U1011OriginalW16ActiveNativeFactors.completedFactors B eta N m.1 A m.2
  change abc.1 * abc.2.1 * abc.2.2 = modulus m ∧ (abc.1 : ℝ) ≤ A ∧ _
  refine ⟨hprod, hleft, ?_, ?_, ?_⟩
  · exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hkW, hk0])).trans hp1)
  · have hspectral : (N : ℝ) ^ (7 / 32 : ℝ) ≤ (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hNr.le (by nlinarith)
    have hcommon : 0 ≤ A * (abc.1 : ℝ) * (abc.2.1 : ℝ) ^ 5 * (abc.2.2 : ℝ) ^ 2 := by positivity
    have hh := mul_le_mul_of_nonneg_right hspectral hcommon
    have hh' : (N : ℝ) ^ (7 / 32 : ℝ) * A * (abc.1 : ℝ) *
        (abc.2.1 : ℝ) ^ 5 * (abc.2.2 : ℝ) ^ 2 ≤
        (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * (abc.1 : ℝ) *
          (abc.2.1 : ℝ) ^ 5 * (abc.2.2 : ℝ) ^ 2 := by
      simpa only [mul_assoc] using hh
    exact hh'.trans (h2.trans ((Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hkW, hk0])).trans hp2))
  · exact h3.trans ((Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hkW, hk0])).trans hp3)

end
end ImbalancedChen.P5Z.U1011SameRhoWCompleteScaleFactors
