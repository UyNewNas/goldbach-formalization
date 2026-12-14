import ImbalancedChen.F043V4AttachedGammaSupport
import ImbalancedChen.P5OriginalOrdinaryWholeAtomMediumGates
import ImbalancedChen.P5OriginalCommonBetaActualParameters

/-!
F043.6.roles / F043.9.rev1. SOURCE CANDIDATE.
Frozen coefficient-appendix.tex 252--280: zeta and common beta
precede analytic kappa and trim. Use the already-existing delta-scale
ordinary whole-atom supplier, not the later kappa-scale beta choice.
The actual HB query is A=U*x^(-zeta), not commonQuery.
Two private arithmetic helpers ported from the original ordinary
whole-atom medium module (blob 770a0c3cd09d908fc0eff8033145a7db928d6e90).
Numerical gates only; dyadic analytic atom/SW/PP closure remains open.
-/
namespace ImbalancedChen.P5Z.F043V4FixedBetaMediumGates
noncomputable section
open Classical Filter
open scoped BigOperators
open ImbalancedChen
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenNearCapBoxProfiles OriginalNearCapRealEndpointGeometry
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenNearCapCommonSmallParameters (kappaMax ellMax)
open U1011OriginalFifteenMediumNumericGates
open OriginalCommonBetaActualParameters
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment F043V4WholeCellEndpointReserve
open F043V4WholeCellBetaCapacity

private theorem eventually_fixed_power_in_chart {c t a b : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hg : a < (1 - t) * b) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      c * (N : ℝ) ^ (1 - t) ≤ x → (N : ℝ) ^ a ≤ x ^ b := by
  have hp : 0 < c ^ b := Real.rpow_pos_of_pos hc _
  filter_upwards [eventually_const_mul_rpow_le_rpow (c ^ b)⁻¹ hg] with N hN
  intro x hx
  have hpaid : (N : ℝ) ^ a ≤ c ^ b * (N : ℝ) ^ ((1 - t) * b) := by
    have hm := mul_le_mul_of_nonneg_left hN hp.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] using hm
  calc
    _ ≤ c ^ b * (N : ℝ) ^ ((1 - t) * b) := hpaid
    _ = (c * (N : ℝ) ^ (1 - t)) ^ b := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
        ← Real.rpow_mul (Nat.cast_nonneg N)]
    _ ≤ x ^ b := Real.rpow_le_rpow
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hx hb

private theorem fixed_numeric_of_local_reserves {N : ℕ} {x U z A a b c : ℝ}
    (hN : 0 < (N : ℝ)) (hx : 1 < x) (hz : 0 < z)
    (hU : 0 < U) (hA : A = innerQuery x U z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (haa : a ≤ A)
    (h1 : A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 3 * z))
    (h2 : (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 3 * z))
    (h3 : (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 3 * z)) :
    NumericGates N x U a b c (z / 2000) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hAp : 0 < A := by rw [hA, innerQuery]; positivity
  have hL : 0 < Real.log x := Real.log_pos hx
  have hAl : Real.log A = Real.log U - z * Real.log x := by
    rw [hA, innerQuery, Real.log_mul hU.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    ring
  have hla := (Real.log_le_log_iff ha hAp).mpr haa
  have hl1 := (Real.le_rpow_iff_log_le (by positivity : 0 < A ^ 2 * b * c ^ 2) hx0).mp h1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hb.ne'] at hl1
  simp only [Real.log_pow] at hl1
  have hl2 := (Real.le_rpow_iff_log_le
    (by positivity : 0 < (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2) hx0).mp h2
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hAp.ne', Real.log_rpow hN] at hl2
  simp only [Real.log_pow] at hl2
  have hl3 := (Real.le_rpow_iff_log_le
    (by positivity : 0 < (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) hx0).mp h3
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hAp.ne', Real.log_rpow (div_pos (mul_pos hAp hc) hb),
    Real.log_div (mul_ne_zero hAp.ne' hc.ne') hb.ne', Real.log_mul hAp.ne' hc.ne'] at hl3
  simp only [Real.log_pow] at hl3
  have hzL := mul_pos hz hL
  unfold NumericGates
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Real.log_lt_log_iff ha (mul_pos hU (Real.rpow_pos_of_pos hx0 _))).mp
    rw [Real.log_mul hU.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    nlinarith


  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hb.ne', Real.log_rpow hx0]
    simp only [Real.log_pow]
    nlinarith
  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_mul (by positivity) hU.ne', Real.log_rpow hN, Real.log_rpow hx0]
    simp only [Real.log_pow]
    nlinarith
  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_rpow hU, Real.log_rpow hb, Real.log_rpow hc, Real.log_rpow hx0]
    nlinarith

theorem wholeCell_selected_cell {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) :
    k.1 ∈ selectedCells n := (mem_selectedCells k.1).mpr h.tag

/-- Actual original common-beta budget, fixed before kappa. -/
theorem fixed_beta_cell_reserve {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    {nu0 epsilon : ℝ} (hnu : 0 < nu0)
    (he : epsilon < epsilonBudget n eta nu0) :
    nu0*epsilon ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/8 := by
  have hm : (ellMax n eta:ℝ) ≤
      (delta (ownerPolicy k) (ownerBox k) eta:ℝ)/2 := by
    exact_mod_cast U1011OriginalSixteenNearCapCommonSmallParameters.ellMax_le_cell
      eta k.1 (wholeCell_selected_cell h)
  have he' : epsilon ≤ (ellMax n eta:ℝ)/(4*nu0) :=
    he.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmul := (le_div_iff₀ (by positivity : 0 < 4*nu0)).mp he'
  nlinarith

theorem fixed_zeta_cell_reserve {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) :
    1024*zeta n eta ≤ (delta (ownerPolicy k) (ownerBox k) eta:ℝ) := by
  have hm : (kappaMax n eta:ℝ) ≤
      (delta (ownerPolicy k) (ownerBox k) eta:ℝ)/64 := by
    exact_mod_cast U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell
      eta k.1 (wholeCell_selected_cell h)
  unfold zeta
  linarith

/-- W has the same fixed beta budget as selected, with kappa=0 used
only in the stronger pre-beta numeric supplier. The analytic kappa
is not used to choose or modify the coefficient. -/
theorem W_fixed_beta_reserves {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : ownerPolicy k = wPolicy) {A nu0 epsilon : ℝ}
    (hA : 1 ≤ A) (hAu : A ≤ (N:ℝ)^(1/3:ℝ))
    (hnu : 0 < nu0) (he : epsilon < epsilonBudget n eta nu0)
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta:ℝ)) :
    let abc := cellFactors n N m r eta A k
    let C := (N:ℝ)^(nu0*epsilon)*abc.2.2
    abc.1 ≤ A ∧ A^2*abc.2.1*C^2 ≤ (N:ℝ)^(1-4*zeta n eta) ∧
      (N:ℝ)^(7/32:ℝ)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-4*zeta n eta) ∧
      (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-4*zeta n eta) := by
  have hz := fixed_zeta_cell_reserve h
  have he' := fixed_beta_cell_reserve h hnu he
  rw [hp] at hz he'
  have hz0 := (analytic_choice_bounds n eta heta).1
  have hd : 0 < (delta wPolicy (ownerBox k) eta:ℝ) := by linarith
  have hk : (0:ℝ) ≤ (delta (ownerPolicy k) (ownerBox k) eta:ℝ)/64 := by rw [hp]; positivity
  have hB : nu0*epsilon ≤ (delta wPolicy (ownerBox k) eta:ℝ)/4 := by linarith
  obtain ⟨hl,h1,h2,h3⟩ := W_wholeCell_beta_envelope hN heta h hp A hA hAu
    (kappa := 0) le_rfl hk hB hpad hrw
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  simp only [mul_zero,add_zero,mul_one] at h2
  exact ⟨hl,h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith)),
    h2.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith)),
    h3.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))⟩

/-- One fixed-order threshold for both actual endpoint programs.
The caller's actual U determines the same occurrenceGroups in tensor.
No commonQuery or post-kappa beta choice is substituted. -/
theorem exists_fixed_beta_wholeCell_medium_threshold
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu0 epsilon : ℝ)
    (hnu : 0 < nu0) (he0 : 0 < epsilon)
    (he : epsilon < epsilonBudget n eta nu0)
    {c C kappa trim : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hk0 : 0 < kappa) (hk : kappa ≤ sigma n eta/200)
    (ht0 : 0 < trim) (ht : trim < kappa/(4*(1+kappa))) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, ∀ x : ℝ,
      c*(N:ℝ)^(1-trim) ≤ x → x ≤ C*N →
      1 < x ∧ C⁻¹*x ≤ N ∧ (N:ℝ) ≤ x^(1+kappa) ∧
      ∀ U : ℝ, x^(2*zeta n eta) ≤ U → U ≤ x^(1/3+zeta n eta/2) →
      ∀ (m r : ℕ) (rho : ℝ) (M : Set (ℝ × ℝ)) (k : Key n m r),
        WholeCell eta rho M k.1 k.2.1 k.2.2 →
        fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta →
        roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta:ℝ) →
        let A := innerQuery x U (zeta n eta)
        let abc := cellFactors n N m r eta A k
        NumericGates N x U abc.1 abc.2.1 ((N:ℝ)^(nu0*epsilon)*abc.2.2) (sigma n eta) := by
  obtain ⟨NO,hNO,hOrd⟩ :=
    OriginalOrdinaryWholeAtomMediumGates.exists_actual_ordinary_whole_box_medium_threshold
      n eta heta nu0 epsilon hnu he0 he hc hC hk0 hk ht0 ht
  obtain ⟨NQ,hNQ,hQuery⟩ := exists_original15_medium_numeric_threshold
    n eta heta hc hC hk0 hk ht0 ht
  obtain ⟨hz,hzu,_,_⟩ := analytic_choice_bounds n eta heta
  let z := zeta n eta
  have hkz : kappa ≤ z/400000 := by dsimp [sigma] at hk; dsimp [z]; linarith
  have hfrac : kappa/(4*(1+kappa)) ≤ kappa/4 :=
    div_le_div_of_nonneg_left hk0.le (by norm_num) (by linarith)
  have htiny : trim < z/1000000 := by linarith [ht.trans_le hfrac]
  have hprod := mul_pos ht0 hz
  have hg1 : 1-4*z < (1-trim)*(1-3*z) := by nlinarith
  have hg2 : 2-4*z < (1-trim)*(2-3*z) := by nlinarith
  obtain ⟨NP,hNP⟩ := Filter.eventually_atTop.mp
    ((eventually_fixed_power_in_chart hc (by linarith : 0 ≤ 1-3*z) hg1).and
      (eventually_fixed_power_in_chart hc (by linarith : 0 ≤ 2-3*z) hg2))
  refine ⟨max NO (max NQ NP), hNO.trans (le_max_left _ _), ?_⟩
  intro N hN x hlow hhigh
  have hNO' := (le_max_left NO (max NQ NP)).trans hN
  have hNQ' := ((le_max_left NQ NP).trans (le_max_right NO (max NQ NP))).trans hN
  have hNP' := ((le_max_right NQ NP).trans (le_max_right NO (max NQ NP))).trans hN
  have hNN : 1 < N := by omega
  obtain ⟨hx,hlo,hhi,hOU⟩ := hOrd N hNO' x hlow hhigh
  obtain ⟨_,_,_,hQU⟩ := hQuery N hNQ' x hlow hhigh
  refine ⟨hx,hlo,hhi,?_⟩
  intro U hUlo hUhi m r rho M k h hpad hrw
  let A := innerQuery x U z
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  obtain ⟨hulo,huhi,ha⟩ := wholeCell_marked_upper_bounds h
  obtain ⟨hv0,hva,hvlate,hcubes⟩ := wholeCell_residual_upper_data h
  have huhi' : ∀ i, u i ≤ ((ownerBox k).hi i:ℝ) +
      endpointPadding (ownerPolicy k) (ownerBox k) eta :=
    fun i => (huhi i).trans (add_le_add_left hpad _)
  by_cases hp : (ownerPolicy k).val < 15
  · have hnW : ownerPolicy k ≠ wPolicy := by
      intro heq
      rw [heq] at hp
      exact (by decide : ¬ wPolicy.val < 15) hp
    have hg := (hOU U hUlo hUhi k.1 (wholeCell_selected_cell h)
      hp u hulo huhi' v hv0 hva (roughWidth r m) hrw hcubes).2.2.2
    simpa only [cellFactors, occurrenceGroups, if_neg hnW,
      OriginalOrdinaryWholeAtomMediumGates.betaEndpointFactors,
      OriginalOrdinaryWholeAtomMonomials.endpointFactors, runLevel] using hg
  · have hW : ownerPolicy k = wPolicy := by
      apply Fin.ext
      have hh := (ownerPolicy k).isLt
      change (ownerPolicy k).val = 15
      omega
    obtain ⟨hA,hAu,_⟩ := hQU U hUlo hUhi
    obtain ⟨hl,h1,h2,h3⟩ := W_fixed_beta_reserves hNN heta h hW hA hAu hnu he hpad hrw
    obtain ⟨ha,hb,hc'⟩ := cellFactors_positive hNN eta A k
    have hNp : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans hNN)
    have hUp : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hUlo
    have hCp := mul_pos (Real.rpow_pos_of_pos hNp (nu0*epsilon)) hc'
    have hpays := hNP N hNP'
    exact fixed_numeric_of_local_reserves hNp hx hz hUp rfl ha hb hCp hl
      (h1.trans (hpays.1 x hlow)) (h2.trans (hpays.2 x hlow)) (h3.trans (hpays.2 x hlow))

#print axioms wholeCell_selected_cell
#print axioms fixed_beta_cell_reserve
#print axioms fixed_zeta_cell_reserve
#print axioms W_fixed_beta_reserves
#print axioms exists_fixed_beta_wholeCell_medium_threshold
end
end ImbalancedChen.P5Z.F043V4FixedBetaMediumGates
