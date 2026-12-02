import ImbalancedChen.P2EnhancedSingletonTwoFormNormalizer
import ImbalancedChen.FullPowerEulerNormalization
import Mathlib.Data.Nat.Choose.Factorization
import MathlibNt.Wu2008DoubleSieve.BoxMassUniform

/-!
Uniform scales for the finite two-condition Selberg count on the
original Rosser boundary moduli.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical Topology

private theorem floor_div_lower {z p : ℕ} (hp : 0 < p) (hpz : p ≤ z) :
    (z : ℝ) / (2 * p) ≤ (z / p : ℕ) := by
  have hquot : 0 < z / p := Nat.div_pos hpz hp
  have hrem : z % p ≤ p * (z / p) :=
    (Nat.mod_lt _ hp).le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ z / p by omega))
  rw [div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr hp))]
  have hn : z ≤ p * (z / p) + p * (z / p) := by
    nth_rw 1 [← Nat.mod_add_div z p]
    exact Nat.add_le_add_right hrem _
  have hr : (z : ℝ) ≤ (p : ℝ) * (z / p : ℕ) + (p : ℝ) * (z / p : ℕ) := by exact_mod_cast hn
  linarith

private theorem factorial_factorization_ge_div {z p : ℕ} (hp : p.Prime) :
    z / p ≤ z.factorial.factorization p := by
  let b := max 1 (Nat.log p z) + 1
  have h : Nat.log p z < b := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
  rw [Nat.factorization_factorial hp h]
  have h1 : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl, by
    exact lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)⟩
  simpa only [pow_one] using (single_le_sum (fun i _ => Nat.zero_le (z / p ^ i)) h1)

private theorem prime_log_div_sum_le_two_log (z : ℕ) (hz : 0 < z) :
    (∑ p ∈ primesBelowCap z, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (z : ℝ) := by
  let S := primesBelowCap z
  have hzR : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hsub : S ⊆ z.factorial.factorization.support := by
    intro p hp
    obtain ⟨hpz, hpP⟩ := mem_primesBelowCap.mp hp
    exact Finsupp.mem_support_iff.mpr (hpP.factorization_pos_of_dvd z.factorial_ne_zero
      (Nat.dvd_factorial hpP.pos hpz.le)).ne'
  have hsum :
      (∑ p ∈ S, (z.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        Real.log (z.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
  have hlog : Real.log (z.factorial : ℝ) ≤ (z : ℝ) * Real.log (z : ℝ) := by
    have h0 : (0 : ℝ) < z.factorial := Nat.cast_pos.mpr (Nat.factorial_pos z)
    have hpow : (z.factorial : ℝ) ≤ ((z ^ z : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow z
    have h := Real.log_le_log h0 hpow
    rw [Nat.cast_pow, Real.log_pow] at h
    exact h
  calc
    _ ≤ ∑ p ∈ S, 2 / (z : ℝ) * ((z.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpz, hpP⟩ := mem_primesBelowCap.mp hp
      have h1 := (floor_div_lower hpP.pos hpz.le).trans
        (show (z / p : ℕ) ≤ (z.factorial.factorization p : ℝ) by exact_mod_cast factorial_factorization_ge_div hpP)
      have h2 := (div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr hpP.pos))).mp h1
      have h3 : (1 : ℝ) / p ≤ 2 / (z : ℝ) * (z.factorial.factorization p : ℝ) := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hpP.pos)).mpr
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact (le_div_iff₀ hzR).mpr (by nlinarith only [h2])
      simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg p)
    _ ≤ 2 / (z : ℝ) * ((z : ℝ) * Real.log (z : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.trans hlog) (by positivity)
    _ = _ := by field_simp [hzR.ne']

/-- The first log moment of the actual two-condition density is bounded
by four logs of the sieve cap, including primes with two distinct roots. -/
theorem singletonJointSieve_logMoment_le (N M z : ℕ) (P : Finset ℕ) (hz : 0 < z)
    (hEven : Even N) (hP : ∀ p ∈ P, ¬p ∣ N) :
    (∑ p ∈ singletonJointPrimes M z,
      (singletonJointSieve N M z P hEven hP).nu p * Real.log (p : ℝ)) ≤
        4 * Real.log (z : ℝ) := by
  have hsub : singletonJointPrimes M z ⊆ primesBelowCap z := fun p hp =>
    mem_primesBelowCap.mpr ⟨mem_range.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  calc
    _ ≤ ∑ p ∈ singletonJointPrimes M z, 2 * (Real.log (p : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      have hpP := (mem_filter.mp hp).2.1
      rw [singletonJointSieve_nu_prime _ _ _ _ _ _ hpP]
      have h2 : (singletonRootCount P p : ℝ) ≤ 2 := by
        unfold singletonRootCount
        split_ifs <;> norm_num
      convert (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg p))
        (Real.log_natCast_nonneg p)) using 1
      ring
    _ ≤ ∑ p ∈ primesBelowCap z, 2 * (Real.log (p : ℝ) / p) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [prime_log_div_sum_le_two_log z hz]

private theorem progression_product_le (M z : ℕ) (hM : 0 < M) :
    (∏ p ∈ singletonJointPrimes M z, (1 - 1 / (p : ℝ))) ≤
      primeEulerProduct z * (M : ℝ) / (Nat.totient M : ℝ) := by
  let a := fun p : ℕ => 1 - 1 / (p : ℝ)
  let S := primesBelowCap z
  let T := S.filter (fun p => p ∣ M)
  let U := singletonJointPrimes M z
  have ha (p : ℕ) (hp : p.Prime) : 0 ≤ a p ∧ a p ≤ 1 := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    exact ⟨sub_nonneg.mpr ((div_le_one hpp).mpr hp'),
      sub_le_self _ (div_nonneg zero_le_one hpp.le)⟩
  have hU : U = S.filter (fun p => ¬p ∣ M) := by
    ext p
    simp only [U, S, singletonJointPrimes, mem_filter, mem_primesBelowCap, mem_range, and_assoc]
  have hf : (∏ p ∈ U, a p) * (∏ p ∈ T, a p) = primeEulerProduct z := by
    rw [hU, mul_comm]
    exact prod_filter_mul_prod_filter_not S (fun p => p ∣ M) a
  have hphiQ := Nat.totient_eq_mul_prod_factors M
  have hphi : (Nat.totient M : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, a p := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hphiQ
    simpa only [a, one_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_prod, Rat.cast_inv] using h
  have hT : T ⊆ M.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primesBelowCap.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2, hM.ne'⟩
  have hle : (∏ p ∈ M.primeFactors, a p) ≤ ∏ p ∈ T, a p :=
    prod_le_prod_of_subset_of_le_one hT
      (fun p hp => (ha p (Nat.prime_of_mem_primeFactors hp)).1)
      (fun p hp _ => (ha p (Nat.prime_of_mem_primeFactors hp)).2)
  have hU0 : 0 ≤ ∏ p ∈ U, a p := prod_nonneg (fun p hp => (ha p (mem_filter.mp hp).2.1).1)
  change (∏ p ∈ U, a p) ≤ _
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM))).mpr
  calc
    _ = (M : ℝ) * ((∏ p ∈ U, a p) * ∏ p ∈ M.primeFactors, a p) := by rw [hphi]; ring
    _ ≤ (M : ℝ) * ((∏ p ∈ U, a p) * ∏ p ∈ T, a p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hU0) (Nat.cast_nonneg M)
    _ = _ := by rw [hf, mul_comm]

private theorem joint_mask_primes_eq (N M cap z : ℕ) (y : ℝ)
    (hcop : ∀ p ∈ actualSmallPrimeFinset N cap y, p.Coprime M) :
    (singletonJointPrimes M z).filter (· ∈ actualSmallPrimeFinset N cap y) =
      (actualSmallPrimeFinset N cap y).filter (· < z) := by
  ext p
  simp only [singletonJointPrimes, mem_filter, mem_range]
  constructor
  · exact fun h => ⟨h.2, h.1.1⟩
  · intro h
    have hp := actualSmallPrimeFinset_prime N cap y p h.1
    exact ⟨⟨h.2, hp, hp.coprime_iff_not_dvd.mp (hcop p h.1)⟩, h.1⟩

private theorem finiteSieveDensity_eventually_ge_full_cutoff :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
      c / Real.log (N : ℝ) ≤ finiteSieveDensity N N := by
  let c := Real.exp (-Real.eulerMascheroniConstant) * twinPrimeConstant
  have hc : 0 < c := mul_pos (Real.exp_pos _) twinPrimeConstant_pos
  refine ⟨c, hc, ?_⟩
  have ha := tendsto_finiteSieveDensity_power_normalized (a := 1) zero_lt_one
  have h := ha.eventually (lt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) <
      2 * Real.exp (-Real.eulerMascheroniConstant) / (1 : ℝ) by
    have := Real.exp_pos (-Real.eulerMascheroniConstant)
    linarith [show 2 * Real.exp (-Real.eulerMascheroniConstant) / (1 : ℝ) =
      2 * Real.exp (-Real.eulerMascheroniConstant) by rw [div_one]]))
  simp only [Filter.eventually_inf_principal, Real.rpow_one, Nat.ceil_natCast, Set.mem_ofPred_eq] at h
  filter_upwards [h, eventually_ge_atTop 2] with N h hN
  intro hEven
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h' := h ⟨by omega, hEven⟩
  have hlow := (lt_div_iff₀ (singularSeries_pos N)).mp h'
  apply (div_le_iff₀ hlog).mpr
  exact (mul_le_mul_of_nonneg_left (twinPrimeConstant_le_singularSeries N) (Real.exp_pos _).le).trans hlow.le

private theorem strict_mask_ratio_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      finiteSieveDensity N (Nat.ceil ((N : ℝ) ^ δ)) ≤
        (1 + 1 / δ) * finiteSieveDensity N N := by
  have ht := tendsto_finiteSieveDensity_power_ratio hδ zero_lt_one
  have h := ht.eventually (gt_mem_nhds (show 1 / δ < 1 + 1 / δ by linarith))
  simp only [Filter.eventually_inf_principal, Real.rpow_one, Nat.ceil_natCast, Set.mem_ofPred_eq] at h
  filter_upwards [h, eventually_ge_atTop 2] with N h hN
  intro hEven
  have hd : finiteSieveDensity N N > 0 := by
    simpa only [actualSmallEulerProduct_eq_finiteSieveDensity N N (N : ℝ) le_rfl, Nat.ceil_natCast] using
      actualSmallEulerProduct_pos N N (N : ℝ) hEven
  exact ((div_lt_iff₀ hd).mp (h ⟨by omega, hEven⟩)).le

private theorem joint_mask_euler_le {δ : ℝ} (hδ : 0 < δ) (N M cap : ℕ) (y : ℝ)
    (hEven : Even N) (hyN : y ≤ N) (hcap : y ≤ (cap : ℝ))
    (hcop : ∀ p ∈ actualSmallPrimeFinset N cap y, p.Coprime M)
    (hRatio : finiteSieveDensity N (Nat.ceil ((N : ℝ) ^ δ)) ≤
      (1 + 1 / δ) * finiteSieveDensity N N) :
    let z := Nat.ceil ((N : ℝ) ^ δ)
    (∏ p ∈ (singletonJointPrimes M z).filter (· ∈ actualSmallPrimeFinset N cap y),
      (1 - 1 / ((p : ℝ) - 1))) ≤ (1 + 1 / δ) * actualSmallEulerProduct N cap y := by
  dsimp only
  let z := Nat.ceil ((N : ℝ) ^ δ)
  have hK : 1 ≤ 1 + 1 / δ := by linarith [div_pos (show 0 < (1 : ℝ) by norm_num) hδ]
  rw [joint_mask_primes_eq N M cap z y hcop]
  by_cases hz : (z : ℝ) ≤ y
  · rw [actualSmallPrimeFinset_filter_lt N cap y z hz]
    change actualSmallEulerProduct N cap (z : ℝ) ≤ _
    rw [actualSmallEulerProduct_eq_finiteSieveDensity N cap _ (hz.trans hcap),
      actualSmallEulerProduct_eq_finiteSieveDensity N cap _ hcap, Nat.ceil_natCast]
    exact hRatio.trans (mul_le_mul_of_nonneg_left
      (finiteSieveDensity_antitone hEven (by simpa only [Nat.ceil_natCast] using Nat.ceil_mono hyN))
      (zero_le_one.trans hK))
  · have hEq : (actualSmallPrimeFinset N cap y).filter (· < z) = actualSmallPrimeFinset N cap y := by
      apply filter_eq_self.mpr
      intro p hp
      exact_mod_cast (mem_actualSmallPrimeFinset.mp hp).2.2.2.trans (lt_of_not_ge hz)
    rw [hEq]
    change actualSmallEulerProduct N cap y ≤ _
    exact le_mul_of_one_le_left (actualSmallEulerProduct_pos N cap y hEven).le hK

private theorem progression_euler_power_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      primeEulerProduct (Nat.ceil ((N : ℝ) ^ δ)) ≤ A / Real.log (N : ℝ) := by
  let A := 1 + Real.exp (-Real.eulerMascheroniConstant) / δ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  have h := (tendsto_primeEulerProduct_power_mul_log hδ).eventually
    (gt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) / δ < A by dsimp [A]; linarith))
  filter_upwards [eventually_ge_atTop 2, h] with N hN h
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact ((lt_div_iff₀ hlog).mpr h).le

private theorem joint_power_error_le {θ c : ℝ} (hθ : θ < 1) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      let z := Nat.ceil ((N : ℝ) ^ ((1 - θ) / 128))
      let L := z ^ 8
      (L : ℝ) ^ 8 + z ≤ c * (N : ℝ) ^ (1 - θ) / Real.log (N : ℝ) ^ 2 := by
  let δ := (1 - θ) / 128
  let η := (1 - θ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hη : 0 < η := by dsimp [η]; linarith
  filter_upwards [eventually_ge_atTop 2,
    box_eventually_log_power_budget 2 (show 0 < (2 : ℝ) ^ 65 / c by positivity) hη] with N hN h
  dsimp only
  let z := Nat.ceil ((N : ℝ) ^ δ)
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNR
  have hNδ : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hNR.le hδ.le
  have hz0 : (1 : ℝ) ≤ z := hNδ.trans (Nat.le_ceil _)
  have hz1 : (z : ℝ) ≤ 2 * (N : ℝ) ^ δ := by
    have hz' := Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le δ)
    change (z : ℝ) < _ at hz'
    linarith
  have hZ : (z : ℝ) ≤ (z : ℝ) ^ 64 := by
    simpa only [pow_one] using pow_le_pow_right₀ hz0 (show 1 ≤ (64 : ℕ) by norm_num)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNR
  change (((z ^ 8 : ℕ) : ℝ) ^ 8) + z ≤ _
  calc
    _ ≤ 2 * (z : ℝ) ^ 64 := by
      rw [Nat.cast_pow, ← pow_mul]
      norm_num only [show (8 : ℕ) * 8 = 64 by decide]
      linarith only [hZ]
    _ ≤ 2 * (2 * (N : ℝ) ^ δ) ^ 64 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hz0) hz1 64) (by norm_num)
    _ = (2 : ℝ) ^ 65 * (N : ℝ) ^ η := by
      have hexp : δ * ((64 : ℕ) : ℝ) = η := by
        change (1 - θ) / 128 * 64 = (1 - θ) / 2
        ring
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, hexp, pow_succ' (2 : ℝ) 64, mul_assoc]
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hlog 2)).mpr
      calc
        _ = ((N : ℝ) ^ η * c) * (((2 : ℝ) ^ 65 / c) * Real.log (N : ℝ) ^ 2) := by
          field_simp [hc.ne']
        _ ≤ ((N : ℝ) ^ η * c) * (N : ℝ) ^ η :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (Real.rpow_nonneg hN0.le _) hc.le)
        _ = _ := by
          rw [mul_right_comm, ← Real.rpow_add hN0]
          have he : η + η = 1 - θ := by dsimp [η]; ring
          rw [he, mul_comm]

/-- Uniform upper bound for the original two simultaneous quotient
conditions. The target threshold precedes the modulus, small cutoff,
and covering enumeration cap. It requires no prime AP distribution
input. -/
theorem exists_singletonSiftedPrimeCount_le_euler_scale {θ : ℝ} (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ (M cap : ℕ) (y : ℝ), 0 < M → (M : ℝ) ≤ (N : ℝ) ^ θ →
        y ≤ (N : ℝ) → y ≤ (cap : ℝ) →
        (∀ p ∈ actualSmallPrimeFinset N cap y, p.Coprime M) →
        singletonSiftedPrimeCount N M (actualSmallPrimeFinset N cap y) ≤
          C * ((N : ℝ) / (Nat.totient M : ℝ) / Real.log (N : ℝ) *
            actualSmallEulerProduct N cap y) := by
  let δ := (1 - θ) / 128
  let K := 1 + 1 / δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨A, hA, hAP⟩ := progression_euler_power_bound hδ
  obtain ⟨c, hc, hV⟩ := finiteSieveDensity_eventually_ge_full_cutoff
  have hevent := (eventually_ge_atTop (2 : ℕ)).and
    (hAP.and (hV.and ((strict_mask_ratio_le hδ).and (joint_power_error_le hθ hc))))
  obtain ⟨N₀, hg⟩ := eventually_atTop.mp hevent
  refine ⟨4 * A * K + 1, by positivity, N₀, (hg _ le_rfl).1, ?_⟩
  intro N hN hEven M cap y hm hM hy hcap hcop
  obtain ⟨hN2, hAP, hV, hRatio, herror⟩ := hg N hN
  let z := Nat.ceil ((N : ℝ) ^ δ)
  let L := z ^ 8
  let P := actualSmallPrimeFinset N cap y
  let V := actualSmallEulerProduct N cap y
  let a := ∏ p ∈ singletonJointPrimes M z, (1 - 1 / (p : ℝ))
  let b := ∏ p ∈ (singletonJointPrimes M z).filter (· ∈ P), (1 - 1 / ((p : ℝ) - 1))
  let H := (N : ℝ) / (Nat.totient M : ℝ) / Real.log (N : ℝ) * V
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  have hm0 : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hφ : (0 : ℝ) < Nat.totient M := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hφM : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  have hz2 : 1 < z := Nat.lt_ceil.mpr (by
    rw [Nat.cast_one]
    exact Real.one_lt_rpow hN1 hδ)
  have hP : ∀ p ∈ P, ¬p ∣ N := fun p hp => (mem_actualSmallPrimeFinset.mp hp).2.2.1
  have hL : 1 < L := by
    dsimp [L]
    exact one_lt_pow₀ hz2 (by decide : 8 ≠ 0)
  have hmom :
      2 * (∑ p ∈ singletonJointPrimes M z,
        (singletonJointSieve N M z P hEven hP).nu p * Real.log (p : ℝ)) ≤ Real.log (L : ℝ) := by
    have h := singletonJointSieve_logMoment_le N M z P (by omega) hEven hP
    dsimp [L]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have hmain := singletonSiftedPrimeCount_le_jointEuler N M z P hm hEven hP hcop hL hmom
  change singletonSiftedPrimeCount N M P ≤ 2 * ((N / M + 1 : ℕ) : ℝ) * (a * b) +
    (L : ℝ) ^ 8 + z at hmain
  have ha0 : 0 ≤ a := by
    apply prod_nonneg
    intro p hp
    have hpP := (mem_filter.mp hp).2.1
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hpP.pos)).mpr (by exact_mod_cast hpP.one_lt.le))
  have hb0 : 0 ≤ b := by
    apply prod_nonneg
    intro p hp
    exact (actualSmallPrimeFinset_euler_factor_pos hEven (mem_filter.mp hp).2).le
  have ha : a ≤ A / Real.log (N : ℝ) * M / (Nat.totient M : ℝ) := by
    exact (progression_product_le M z hm).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAP hm0.le) hφ.le)
  have hb : b ≤ K * V := joint_mask_euler_le hδ N M cap y hEven hy hcap hcop (hRatio hEven)
  have hVlow : c / Real.log (N : ℝ) ≤ V := by
    dsimp [V]
    rw [actualSmallEulerProduct_eq_finiteSieveDensity N cap y hcap]
    exact (hV hEven).trans (finiteSieveDensity_antitone hEven
      (by simpa only [Nat.ceil_natCast] using Nat.ceil_mono hy))
  have hNV : (1 : ℝ) ≤ (N : ℝ) / M := by
    apply (one_le_div hm0).mpr
    exact hM.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le hθ.le)
  have hX : ((N / M + 1 : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / M) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [show ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M from Nat.cast_div_le]
  have hmajor : 2 * ((N / M + 1 : ℕ) : ℝ) * (a * b) ≤ (4 * A * K) * H := by
    have hAB := mul_le_mul ha hb hb0 (by positivity)
    calc
      _ ≤ 2 * (2 * ((N : ℝ) / M)) *
          ((A / Real.log (N : ℝ) * M / (Nat.totient M : ℝ)) * (K * V)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hAB (mul_nonneg ha0 hb0) (by positivity)
      _ = _ := by dsimp [H]; field_simp [hm0.ne']; ring
  have hPow : (N : ℝ) ^ (1 - θ) ≤ (N : ℝ) / (Nat.totient M : ℝ) := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hN0.le hφ (hφM.trans hM)
  have herr : (L : ℝ) ^ 8 + z ≤ H := by
    calc
      _ ≤ c * (N : ℝ) ^ (1 - θ) / Real.log (N : ℝ) ^ 2 := herror
      _ = (N : ℝ) ^ (1 - θ) / Real.log (N : ℝ) * (c / Real.log (N : ℝ)) := by ring
      _ ≤ H := mul_le_mul (div_le_div_of_nonneg_right hPow hlog.le) hVlow
        (div_nonneg hc.le hlog.le) (by positivity)
  have hsum : 2 * ((N / M + 1 : ℕ) : ℝ) * (a * b) + ((L : ℝ) ^ 8 + z) ≤ (4 * A * K) * H + H :=
    add_le_add hmajor herr
  linarith only [hmain, hsum, show (4 * A * K + 1) * H = (4 * A * K) * H + H by ring]

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
