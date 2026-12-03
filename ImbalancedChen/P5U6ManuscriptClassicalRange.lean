import ImbalancedChen.P5U6ManuscriptModulusCoefficient
import ImbalancedChen.Part3PrimeAPDistribution
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.P4BLogSavingBudget
import MathlibNt.Wu2008DoubleSieve.ConvolutionBV

/-! The ordinary BV range for the exact sixth-row coefficient, with the
inclusive prime prefix and the primitive coprime mean retained. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section
open Filter
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P5CausalPrimeCorrectionPayment (cutoff)

def manuscriptLongPrimeSum (B : ℝ) (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) : ℝ :=
  ∑ q ∈ (manuscriptModuli N precision E policy).filter (fun q => panModulusCutoff N B < q),
    manuscriptModulusCoefficient N precision E policy q *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q

/-- In the exact long sum, the parity of the retained rough rank chooses
one of the two common Rosser weights. The cutoff is tested on the complete
modulus after attaching the small factor. -/
theorem manuscriptLongPrimeSum_eq_common_beta (B : ℝ) (N : ℕ) (precision : ℝ)
    (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool) :
    let w := manuscriptBetaCutoff N precision
    let L := manuscriptBetaLevel N precision
    let cap := Nat.ceil (cutoff N)
    manuscriptLongPrimeSum B N precision E policy =
      ∑ t ∈ manuscriptRows N E,
        ∑ r ∈ fixedEvenRoughSupport (policy t) N cap w (cutoff N),
          let c := (-1 : ℝ) ^ r.primeFactorsList.length
          c * ∑ s ∈ actualSmallRosserSupport N cap w,
            (if 0 ≤ c then actualSmallRosserMinus N cap w L s else actualSmallRosserPlus N cap w L s) *
            (if panModulusCutoff N B < ((t.1 * t.2) * s) * r then
              finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N (((t.1 * t.2) * s) * r)
            else 0) := by
  let w := manuscriptBetaCutoff N precision
  let L := manuscriptBetaLevel N precision
  let cap := Nat.ceil (cutoff N)
  let test := fun q => if panModulusCutoff N B < q then
    finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q else 0
  have hsum : manuscriptLongPrimeSum B N precision E policy =
      ∑ q ∈ manuscriptModuli N precision E policy,
        manuscriptModulusCoefficient N precision E policy q * test q := by
    rw [manuscriptLongPrimeSum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ => by dsimp only [test]; split_ifs <;> simp
  rw [hsum, manuscriptModulusCoefficient_fubini, manuscriptMarks, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  simp only [manuscriptMarkCoefficient, manuscriptModulus]
  rw [← P5CausalRhoQuotientBridge.sum_eq_active (policy t) N cap w (cutoff N) L
      (fun k => test ((t.1 * t.2) * k)),
    P5CausalRhoFactorization.signed_physical_sum_nested, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have hf := fixedEvenRoughSupport_squarefree (policy t) N cap w (cutoff N) hr
  have hsign : fixedEvenRoughCoefficient (policy t) N cap w (cutoff N) r =
      (-1 : ℝ) ^ r.primeFactorsList.length := by
    unfold fixedEvenRoughSupport at hr
    unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
    rw [if_pos hr, ArithmeticFunction.moebius_apply_of_squarefree hf]
    change (((-1 : ℤ) ^ r.primeFactorsList.length : ℤ) : ℝ) = _
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [P5CausalRhoFactorization.coefficient, hsign, Finset.mul_sum, mul_assoc, test, cap, w, L]

/-- Every term in the long marked range has at least one rough prime
beyond the original pair. The pair with only a small Rosser attachment
is below the ordinary BV cutoff at any fixed logarithmic loss. -/
theorem eventually_manuscript_long_mark_has_rough_factor (B : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ precision : ℝ, precision < 1 / 1000 →
        ∀ (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool) (m : ManuscriptMark),
          m ∈ manuscriptMarks N precision E policy → panModulusCutoff N B < manuscriptModulus m →
          ∃ j ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
            ∃ r ∈ fixedEvenRoughSupport (policy m.1) N (Nat.ceil (cutoff N))
                (manuscriptBetaCutoff N precision) (cutoff N),
              1 < r ∧ m.2 = j * r ∧ (j : ℝ) < manuscriptBetaLevel N precision ∧
              fixedEvenRoughCoefficient (policy m.1) N (Nat.ceil (cutoff N))
                (manuscriptBetaCutoff N precision) (cutoff N) r ≠ 0 := by
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    Wu2008DoubleSieve.eventually_log_rpow_le_rpow B (by norm_num : (0 : ℝ) < 1 / 10)]
    with N hN hlog
  intro precision heSmall E policy m hm hlong
  obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hm
  obtain ⟨j, hj, r, hr, hprod, hjSize, hrCoef⟩ :=
    P5CausalRhoQuotientBridge.active_small_factor _ _ _ _ _ _ hk
  refine ⟨j, hj, r, hr, ?_, hprod, hjSize, hrCoef⟩
  have hrPos := Nat.pos_of_ne_zero
    (fixedEvenRoughSupport_roughPrimeSupportedAt _ _ _ _ _ hr).1
  by_contra hnot
  have hrOne : r = 1 := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  let x := currentChenUpsilon6LogCoordinates N m.1
  obtain ⟨_, hu, _, hv⟩ := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
  have hexp : x 0 + x 1 + precision ≤ 2 / 5 := by
    change x 0 < h at hu
    change x 1 < d at hv
    norm_num [h, d] at hu hv
    linarith only [hu, hv, heSmall]
  have hmod : (manuscriptModulus m : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    simp only [manuscriptModulus, hprod, hrOne, mul_one, Nat.cast_mul]
    rw [← Nat.cast_mul, ← pair_product_power hNr (Finset.mem_filter.mp ht).1]
    calc
      _ ≤ (N : ℝ) ^ (x 0 + x 1) * (N : ℝ) ^ (precision) :=
        mul_le_mul_of_nonneg_left hjSize.le (Real.rpow_nonneg hNp.le _)
      _ = (N : ℝ) ^ (x 0 + x 1 + precision) := (Real.rpow_add hNp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr.le hexp
  apply (not_le_of_gt hlong)
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hNr) _)).mpr
  calc
    _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul hmod hlog (Real.rpow_nonneg (Real.log_pos hNr).le _) (Real.rpow_nonneg hNp.le _)
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num

private theorem primitive_eq_AP_and_centre (N q : ℕ) :
    finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q =
      part3PrimeAPError N N q +
        (chenPrimeDivisorCount N q - part3PrimeAPError N N 1) / (Nat.totient q : ℝ) := by
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _ => 1) N q = chenPrimeAPCount N N q := by
    simp [finiteCongruenceMass, chenPrimeAPCount]
  have hq1 : chenPrimeAPCount N N 1 = ((chenPrimePrefix N).card : ℝ) := by
    simp [chenPrimeAPCount, Nat.ModEq, Nat.mod_one]
  rw [finitePrimitiveDiscrepancy, hAP, chenPrimePrefix_coprime_mass]
  unfold part3PrimeAPError
  rw [hq1, Nat.totient_one, Nat.cast_one, div_one]
  ring

/-- The short-modulus contribution is arbitrarily small in the manuscript
normalization. The complement keeps the original coefficients and exact
primitive error. The cutoff and threshold precede the choice of policy. -/
theorem eventually_manuscript_short_prime_sum_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ precision : ℝ, 0 < precision → precision < 1 / 8 →
        ∀ (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool),
          |manuscriptSignedPrimeSum N precision E policy - manuscriptLongPrimeSum B N precision E policy| ≤
            delta * singularNormalization N := by
  obtain ⟨B, hB, K, hK, hBV⟩ := part3_sum_abs_primeAPError_log_saving 4 (by norm_num)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hBV, eventually_one_le_nat_log,
    Wu2008DoubleSieve.eventually_log_rpow_le_rpow B (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_logSaving_le_singularNormalization (9 * K) (by positivity) 3 le_rfl
      (delta / 2) (half_pos hdelta),
    eventually_powerLog_le_singularNormalization (8 / Real.log 2) 0 2 (by norm_num)
      (delta / 2) (half_pos hdelta)] with N hBVN hlog hsize hpaid hmodPaid
  intro precision he he8 E policy
  let D := panModulusCutoff N B
  let L := Real.log (N : ℝ)
  let M := K * (N : ℝ) / L ^ (4 : ℕ)
  let rho := manuscriptModulusCoefficient N precision E policy
  let S := (manuscriptModuli N precision E policy).filter fun q => q ≤ D
  have hN : 1 < N := by have := hpaid.1; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 1 ≤ D := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2 (by simpa only [one_mul] using hsize)
  have hDN : D ≤ N := by
    apply Nat.floor_le_of_le
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow hlog hB)).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hmem (q : ℕ) (hq : q ∈ S) : q ∈ manuscriptModuli N precision E policy :=
    (Finset.mem_filter.mp hq).1
  have hsub : S ⊆ Finset.Icc 1 D := by
    intro q hq
    have hs := (manuscriptModuli_squarefree_coprime hN he he8 (hmem q hq)).1
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hs.ne_zero, (Finset.mem_filter.mp hq).2⟩
  have hshort : ∑ q ∈ S, |part3PrimeAPError N N q| ≤ M := by
    simpa only [M, L, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using
      hBVN D le_rfl S hsub N le_rfl (fun _ => N)
        (fun q hq => (manuscriptModuli_squarefree_coprime hN he he8 (hmem q hq)).2.symm)
  have hpi : |part3PrimeAPError N N 1| ≤ M := by
    have h1 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 D := by
      intro q hq
      simpa only [Finset.mem_singleton.mp hq] using Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
    simpa only [M, L, Finset.sum_singleton, show (4 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast] using hBVN D le_rfl {1} h1 N le_rfl (fun _ => N) (by simp)
  have hlogD : Real.log (max 1 (D : ℝ)) ≤ L :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le hN1 (by exact_mod_cast hDN))
  have htotient : ∑ q ∈ S, 1 / (Nat.totient q : ℝ) ≤ 8 * L := by
    have h := sum_reciprocal_totient_subset_le_log S D hsub
    linarith only [h, hlogD, hlog]
  have htarget (q : ℕ) (hq : q ∈ S) :
      |rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q| ≤
        |part3PrimeAPError N N q| + (M + L / Real.log 2) * (1 / (Nat.totient q : ℝ)) := by
    have hqN : q ≤ N := (Finset.mem_Icc.mp (hsub hq)).2.trans hDN
    have hqpos : 0 < q := (Finset.mem_Icc.mp (hsub hq)).1
    have hdiv := chenPrimeDivisorCount_le_log_center hqpos hqN
    have hc : |chenPrimeDivisorCount N q - part3PrimeAPError N N 1| ≤ M + L / Real.log 2 := by
      have h := abs_sub (chenPrimeDivisorCount N q) (part3PrimeAPError N N 1)
      rw [abs_of_nonneg (chenPrimeDivisorCount_nonneg _ _)] at h
      linarith only [h, hpi, hdiv]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (manuscriptModulusCoefficient_abs_le_one hN he he8 q)
      (abs_nonneg _)).trans ?_
    rw [one_mul, primitive_eq_AP_and_centre]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have hphi : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
    rw [abs_div, abs_of_nonneg hphi, ← mul_one_div]
    exact mul_le_mul_of_nonneg_right hc (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hsplit : manuscriptSignedPrimeSum N precision E policy =
      (∑ q ∈ S, rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q) +
        manuscriptLongPrimeSum B N precision E policy := by
    rw [manuscriptSignedPrimeSum_eq_modulus_sum, manuscriptLongPrimeSum]
    simpa only [S, rho, D, not_le] using (Finset.sum_filter_add_sum_filter_not
      (manuscriptModuli N precision E policy) (fun q => q ≤ panModulusCutoff N B)
      (fun q => rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q)).symm
  rw [hsplit, add_sub_cancel_right]
  calc
    _ ≤ ∑ q ∈ S, |rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (|part3PrimeAPError N N q| + (M + L / Real.log 2) * (1 / (Nat.totient q : ℝ))) :=
      Finset.sum_le_sum htarget
    _ ≤ M + (M + L / Real.log 2) * (8 * L) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hshort (mul_le_mul_of_nonneg_left htotient (by positivity))
    _ ≤ 9 * M * L + (8 / Real.log 2) * L ^ 2 := by
      have hML : M ≤ M * L := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ L from hlog) hM
      simp only [div_eq_mul_inv]
      nlinarith only [hML]
    _ = (9 * K) * (N : ℝ) / L ^ 3 + (8 / Real.log 2) * L ^ 2 := by
      dsimp only [M]
      field_simp [hL.ne']
    _ ≤ delta * singularNormalization N := by
      have hm : (8 / Real.log 2) * L ^ 2 ≤ delta / 2 * singularNormalization N := by
        simpa only [L, Real.rpow_zero, mul_one] using hmodPaid
      linarith only [hpaid.2, hm]

end
end ImbalancedChen.P5U6CausalLevelGeometry
