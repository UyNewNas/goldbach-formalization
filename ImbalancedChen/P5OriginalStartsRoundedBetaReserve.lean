import ImbalancedChen.P2LowerFiniteCellRawDensityReserve

/-! Pay the actual finite-cell rounded beta loss in the two original starts.
The rounded coefficient need not be a retained first-exit policy: use its
own unit bound over the whole squarefree prime-product divisor carrier.
The same beta sandwich constants and epsilon are used throughout.
The signed raw density, gate-strip rounding loss, support and PP remain. -/
namespace ImbalancedChen.P2LowerFiniteCellRounding

noncomputable section
open Filter Topology
open scoped Classical BigOperators

theorem roundedAbsoluteDensity_le_eulerProduct
    (retainEven : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) :
    reciprocalTotientDensity («universe» N cap w z)
        (fun d => |coefficient retainEven N cap w z tau d|) ≤
      ∏ p ∈ roughPrimeFinset N cap w z, (1 + 1 / ((p : ℝ) - 1)) := by
  have hp : ∀ p ∈ roughPrimeFinset N cap w z, Nat.Prime p :=
    fun _ h => (mem_roughPrimeFinset.mp h).2.1
  have hc : ∀ p ∈ roughPrimeFinset N cap w z, Nat.Coprime p N :=
    fun p h => (hp p h).coprime_iff_not_dvd.mpr (mem_roughPrimeFinset.mp h).2.2.1
  have hprod : (∏ p ∈ (roughPrimeUniverse N cap w z).toFinset, p) =
      (roughPrimeUniverse N cap w z).prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
  have hU : «universe» N cap w z = ((roughPrimeFinset N cap w z).prod id).divisors := by
    unfold «universe» roughProduct
    rw [← hprod, roughPrimeUniverse_toFinset]
    rfl
  unfold reciprocalTotientDensity
  calc
    _ ≤ ∑ d ∈ «universe» N cap w z, 1 / (Nat.totient d : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      exact div_le_div_of_nonneg_right
        (coefficient_abs_le_one retainEven N cap w z tau d) (Nat.cast_nonneg _)
    _ = _ := by
      rw [hU]
      exact reciprocalTotient_sum_divisors_primeProduct N _ hp hc

theorem exists_roundedAbsoluteDensity_le_logRatio :
    ∃ Krough : ℝ, 1 < Krough ∧
      ∀ (retainEven : List ℕ → Bool) (N cap : ℕ), Even N →
        ∀ w z tau : ℝ, 2 ≤ w → w ≤ z →
          reciprocalTotientDensity («universe» N cap w z)
              (fun d => |coefficient retainEven N cap w z tau d|) ≤
            Real.log z / Real.log w * (1 + Krough / Real.log w) := by
  obtain ⟨Krough, hKrough, hinterval⟩ :=
    MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound
  refine ⟨Krough, hKrough, ?_⟩
  intro retainEven N cap hN w z tau hw hwz
  exact ((roundedAbsoluteDensity_le_eulerProduct retainEven N cap w z tau).trans
    (roughPrime_eulerProduct_le_inverseProduct N cap w z hN)).trans
      (hinterval (roughPrimeFinset N cap w z)
        (fun _ hp => roughPrimeFinset_odd_of_even hN hp)
        w z hw hwz (fun _ hp => (mem_roughPrimeFinset.mp hp).2.2.2))

/-- A single epsilon pays the rounded beta term uniformly for EVERY cutoff
between the small cutoff and D^r, including both original starts.
C and K can be those of the actual compiled raw-density theorem. -/
theorem exists_rounded_beta_loss_le_normalized_reserve
    (C K r eta epsilonMax : ℝ) (hC : 0 < C) (_hK : 1 < K)
    (hr : 0 < r) (heta : 0 < eta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/8 ∧
      epsilon < epsilonMax ∧ epsilon^2 ≤ r ∧
      ∃ D0 : ℝ, 2 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
        ∀ N cap : ℕ, 0 < N → Even N →
          ∀ (retainEven : List ℕ → Bool) (z tau : ℝ),
            D^(epsilon^2) ≤ z → z ≤ D^r → D^(epsilon^2) ≤ (cap:ℝ) →
            (actualSmallEulerProduct N cap (D^(epsilon^2)) *
              actualSmallRosserDensityError C K D epsilon) *
              reciprocalTotientDensity («universe» N cap (D^(epsilon^2)) z)
                (fun d => |coefficient retainEven N cap (D^(epsilon^2)) z tau d|) ≤
                  eta * singularSeries N / Real.log D := by
  obtain ⟨B, _hB, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  obtain ⟨Kr, hKr, hrough⟩ := exists_roundedAbsoluteDensity_le_logRatio
  obtain ⟨epsilon, he, he8, heMax, her, hfloor⟩ :=
    exists_normalizedSmallRosser_epsilon_absorbing B C r eta epsilonMax hr heta hepsilonMax
  have hlimit := tendsto_normalizedSmallRosserDensityError_mul_roughMassEnvelope
    B C K Kr r epsilon he
  have hsmall : ∀ᶠ D : ℝ in atTop,
      (B / epsilon^2) * actualSmallRosserDensityError C K D epsilon *
        (r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D)) < eta :=
    (tendsto_order.1 hlimit).2 eta hfloor
  obtain ⟨Dscalar, hDscalar⟩ := eventually_atTop.mp
    (hsmall.and (eventually_four_le_smallRosserPower epsilon he))
  refine ⟨epsilon, he, he8, heMax, her, max 2 Dscalar, le_max_left _ _, ?_⟩
  intro D hD N cap hNpos hN retainEven z tau hwz hzD hwcap
  have hD2 : (2:ℝ) ≤ D := (le_max_left _ _).trans hD
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hscalar := hDscalar D ((le_max_right _ _).trans hD)
  have hw4 := hscalar.2
  have hV := actualSmallEulerProduct_pos N cap (D^(epsilon^2)) hN
  have hVbound := hEuler N cap hNpos hN (D^(epsilon^2)) hw4 hwcap
  rw [Real.log_rpow hDpos] at hVbound
  have hmass0 := hrough retainEven N cap hN (D^(epsilon^2)) z tau (by linarith) hwz
  rw [Real.log_rpow hDpos] at hmass0
  have hzpos : 0 < z := by linarith
  have hzlog := Real.log_le_log hzpos hzD
  rw [Real.log_rpow hDpos] at hzlog
  have hden : 0 < epsilon^2 * Real.log D := mul_pos (sq_pos_of_pos he) hlogD
  have hratio : Real.log z / (epsilon^2 * Real.log D) ≤ r / epsilon^2 := by
    calc
      _ ≤ (r * Real.log D) / (epsilon^2 * Real.log D) :=
        div_le_div_of_nonneg_right hzlog hden.le
      _ = _ := by field_simp [he.ne', hlogD.ne']
  have hKr0 : 0 < Kr := by linarith
  have hfactor : 0 ≤ 1 + Kr / (epsilon^2 * Real.log D) := by positivity
  have hmass := hmass0.trans (mul_le_mul_of_nonneg_right hratio hfactor)
  have hE : 0 ≤ actualSmallRosserDensityError C K D epsilon := by
    unfold actualSmallRosserDensityError
    positivity
  have hQ : 0 ≤ (r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D)) := by positivity
  have hnorm : 0 ≤ singularSeries N / Real.log D :=
    div_nonneg (singularSeries_pos N).le hlogD.le
  calc
    _ ≤ (actualSmallEulerProduct N cap (D^(epsilon^2)) *
        actualSmallRosserDensityError C K D epsilon) *
          ((r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D))) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg hV.le hE)
    _ = actualSmallEulerProduct N cap (D^(epsilon^2)) *
        (actualSmallRosserDensityError C K D epsilon *
          ((r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D)))) := by ring
    _ ≤ (B * singularSeries N / (epsilon^2 * Real.log D)) *
        (actualSmallRosserDensityError C K D epsilon *
          ((r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D)))) :=
      mul_le_mul_of_nonneg_right hVbound (mul_nonneg hE hQ)
    _ = (singularSeries N / Real.log D) *
        ((B / epsilon^2) * actualSmallRosserDensityError C K D epsilon *
          (r / epsilon^2) * (1 + Kr / (epsilon^2 * Real.log D))) := by
      field_simp [he.ne', hlogD.ne']
    _ ≤ (singularSeries N / Real.log D) * eta :=
      mul_le_mul_of_nonneg_left hscalar.1.le hnorm
    _ = eta * singularSeries N / Real.log D := by ring

/-- The existing actual raw-density theorem now has its beta term paid.
No assumption on the signed raw density or gate-strip rounding is added. -/
theorem exists_actual_compiled_raw_density_reserve_paid_beta
    (r eta epsilonMax : ℝ) (hr : 0 < r) (heta : 0 < eta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/8 ∧
      epsilon < epsilonMax ∧ epsilon^2 ≤ r ∧
      ∃ D0 : ℝ, 2 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
        ∀ N cap : ℕ, 0 < N → Even N →
          ∀ (retainEven : List ℕ → Bool) (z tau : ℝ),
            D^(epsilon^2) ≤ z → z ≤ D^r → D^(epsilon^2) ≤ (cap:ℝ) →
            reciprocalTotientDensity (fixedEvenRoughSupport retainEven N cap 0 z)
              (fixedEvenRoughCoefficient retainEven N cap 0 z) -
                actualSmallEulerProduct N cap (D^(epsilon^2)) *
                  roundingLoss retainEven N cap (D^(epsilon^2)) z tau -
                eta * singularSeries N / Real.log D ≤
              physicalDensitySum (P2LowerFiniteCellBetaCompiler.support N cap (D^(epsilon^2)) z)
                (P2LowerFiniteCellBetaCompiler.rho retainEven N cap (D^(epsilon^2)) z tau (D^epsilon)) := by
  obtain ⟨C,K,hC,hK,hsupply⟩ :=
    P2LowerFiniteCellRawDensityReserve.exists_actual_compiled_raw_density_reserve
  obtain ⟨epsilon,he,he8,heMax,her,Db,hDb,hbeta⟩ :=
    exists_rounded_beta_loss_le_normalized_reserve C K r eta epsilonMax hC hK hr heta hepsilonMax
  obtain ⟨Ds,hDs,hraw⟩ := hsupply epsilon he he8
  refine ⟨epsilon,he,he8,heMax,her,max Db Ds,hDb.trans (le_max_left _ _),?_⟩
  intro D hD N cap hNpos hN retainEven z tau hwz hzD hwcap
  have hb := hbeta D ((le_max_left _ _).trans hD) N cap hNpos hN retainEven z tau hwz hzD hwcap
  have hd := hraw D ((le_max_right _ _).trans hD) N cap hN retainEven z tau hwz
  dsimp only at hd
  linarith only [hb,hd]

end
end ImbalancedChen.P2LowerFiniteCellRounding
