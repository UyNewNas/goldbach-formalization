import ImbalancedChen.P3BWallPaidTerminal

/-!
# Original smooth outer count with its exact coprime correction

This consumer uses the actual smooth pair ramp and four paid walls. Its
majorant, density, coprime correction and signed PP use one physical
coefficient family. In particular it can consume the tagged Full87
coefficient without requiring the compact policy's zero correction.
-/

namespace ImbalancedChen.P3BWallPaidTerminal

noncomputable section
open Filter Part3 P4B P4BOuterRampRoughness P3BUpperWallTerminal
open P3BSmoothOuter P3BSmoothOuterMass P3BUpperShellPaid P3BThreeStripReduction
open scoped BigOperators

/-- Keep the signed F044 correction in the same finite outer sum as the
signed PP error. Each precision fixes the coefficient before (N) grows.
The width chosen for both errors is the one used in the wall estimate. -/
theorem eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube
    {densityConstant b kappa sieveExponent : ℝ} (hK : 0 < densityConstant)
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hsievePos : 0 < sieveExponent) (hsieve : sieveExponent < 1)
    (hbelow : sieveExponent < baseline b kappa)
    (Q : ℝ → ℕ → Finset ℕ) (rho : ℝ → ℕ → ℕ → ℝ)
    (hMajor : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N → ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N (Nat.ceil ((N : ℝ) ^ sieveExponent))) then
        (1 : ℝ) else 0) ≤ physicalDivisorSum (Q delta N) (rho delta N) n)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (Q delta N) (rho delta N) ≤
        (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hSmooth : ∀ delta omegaMax : ℝ, 0 < delta → 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) omega
          |∑ q ∈ Q delta N, rho delta N q *
            ((∑ t ∈ labelledPrimeTuples 2 N,
                if Nat.Coprime (labelledProduct t) q then V t else 0) -
              (∑ t ∈ labelledPrimeTuples 2 N, V t)) / (Nat.totient q : ℝ)| ≤
            delta * singularNormalization N ∧
          |primeProductSignedError 2 N N (Q delta N) (rho delta N) V| ≤
            C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  classical
  intro tolerance htolerance
  let J := Real.log (1 / b)
  have hJ : 0 < J := Real.log_pos ((one_lt_div hb).mpr hb1)
  let budget := densityConstant + J + 6
  have hBudget : 0 < budget := by dsimp [budget]; linarith
  let delta := min 1 (tolerance / budget)
  have hdelta : 0 < delta := lt_min zero_lt_one (div_pos htolerance hBudget)
  have hdeltaOne : delta ≤ 1 := min_le_left _ _
  have hdeltaBudget : delta * budget ≤ tolerance :=
    (le_div_iff₀ hBudget).mp (min_le_right _ _)
  have hconstant : (J + delta) * (densityConstant + delta) + 4 * delta ≤
      densityConstant * J + tolerance := by
    have hSquare : delta * delta ≤ delta := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdeltaOne hdelta.le
    dsimp only [budget] at hdeltaBudget
    nlinarith only [hSquare, hdeltaBudget, hdelta.le]
  obtain ⟨omegaMax, hOmegaMax, hWall⟩ :=
    exists_uniform_three_wall_budget hb hb1 hsievePos hbelow delta hdelta
  obtain ⟨omega, homega, hwidth, C, _, hSmoothN⟩ := hSmooth delta omegaMax hdelta hOmegaMax
  let V (N : ℕ) := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) omega
  have hPP : ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N (Q delta N) (rho delta N) (V N)| ≤
        delta * singularNormalization N :=
    eventually_le_singularNormalization_of_logCube hdelta
      (hSmoothN.mono fun N hN hEven => (hN hEven).2)
  have hMass := eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips hb hb1 hkappa
    homega hdelta (eventually_four_strips_le_of_three_strips hkappa hdelta (hWall omega homega hwidth))
  have hCapCost : ∀ᶠ N : ℕ in atTop,
      (Nat.ceil ((N : ℝ) ^ sieveExponent) : ℝ) ≤ delta * singularNormalization N := by
    simpa only [one_mul, pow_zero, mul_one] using
      eventually_ceil_powerLog_le_singularNormalization 1 sieveExponent 0
        (by norm_num) hsieve delta hdelta
  have hCutoffCost : ∀ᶠ N : ℕ in atTop,
      manuscriptHalfProductCutoff kappa N + 1 ≤ delta * singularNormalization N := by
    simpa only [manuscriptHalfProductCutoff, pow_zero, mul_one] using
      eventually_powerLog_add_one_le_singularNormalization
        2 (1 - kappa) 0 (by linarith) delta hdelta
  filter_upwards [hMajor delta hdelta, hDensity delta hdelta, hSmoothN, hPP,
    hMass, hCapCost, hCutoffCost, eventually_singularNormalization_pos,
    eventually_ge_atTop (2 : ℕ)] with N hMajorN hDensityN hSmoothN hPPN
    hMassN hCapN hCutoffN hPos hN
  intro hEven
  let T := manuscriptHalfProductCutoff kappa N
  let M := ∑ t ∈ labelledPrimeTuples 2 N, V N t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    (smoothPhysicalPairOuterRamp_bounds b N T omega t).1
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hT : 0 < T := by
    dsimp [T, manuscriptHalfProductCutoff]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans hN1) _)
  have hMain : M * physicalDensitySum (Q delta N) (rho delta N) ≤
      ((J + delta) * (densityConstant + delta)) * singularNormalization N := by
    calc
      _ ≤ M * ((densityConstant + delta) * (singularSeries N / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hDensityN hEven) hM
      _ ≤ ((J + delta) * ((N : ℝ) / Real.log (N : ℝ))) *
          ((densityConstant + delta) * (singularSeries N / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right (hMassN hEven)
          (mul_nonneg (add_nonneg hK.le hdelta.le) (densityScale_pos hN).le)
      _ = _ := by rw [← sourceMassScale_mul_densityScale N]; ring
  have hBase := P3BIntegerShift.RealB_cast_le_labelled_outer_density_plus_PP
    (b := b) (T := T) N (Nat.ceil ((N : ℝ) ^ sieveExponent))
    (Q delta N) (rho delta N) (V N) hb1 hT.le
    (fun t ht => actual_W_le_smoothPhysicalPairOuterRamp hN1 hT homega ht)
    (hMajorN hEven)
  have hCorrection := (le_abs_self _).trans (hSmoothN hEven).1
  have hDistribution := (le_abs_self _).trans (hPPN hEven)
  have hBound := hBase.trans
    (add_le_add (add_le_add (add_le_add (add_le_add hMain hCorrection)
      hDistribution) hCapN) hCutoffN)
  refine hBound.trans ?_
  calc
    _ = ((J + delta) * (densityConstant + delta) + 4 * delta) *
          singularNormalization N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconstant hPos.le

end
end ImbalancedChen.P3BWallPaidTerminal
