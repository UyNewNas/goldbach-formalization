import ImbalancedChen.CurrentChenMeanLedger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ImbalancedChen.S1WarmStarts

open Filter
open scoped Classical BigOperators

noncomputable section

/-- The finite physical rho and exactly its active positive carrier.  The
caller binds these fields to the original F075 compiler, not to an
arbitrarily chosen comparison sieve. -/
structure PhysicalWeight where
  active : Finset ℕ
  rho : ℕ → ℝ

def PhysicalWeight.poly (W : PhysicalWeight) (n : ℕ) : ℝ :=
  ∑ q ∈ W.active, if q ∣ n then W.rho q else 0

def PhysicalWeight.density (W : PhysicalWeight) : ℝ :=
  ∑ q ∈ W.active, W.rho q / (Nat.totient q : ℝ)

def PhysicalWeight.pp (W : PhysicalWeight) (N : ℕ) : ℝ :=
  ∑ q ∈ W.active, W.rho q *
    finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q

def PhysicalWeight.correction (W : PhysicalWeight) (N : ℕ) : ℝ :=
  ∑ q ∈ W.active, W.rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
    chenCentrePrimeAPCount N N q)

/-- Both negative atoms are literal. The full prime prefix is first
recentered to its coprime mean and then the centre primes are excluded
from the numerator; neither correction is silently erased. -/
theorem actual_AP_eq_primitive_plus_total_mean_sub (N q : ℕ) :
    chenPrimeAPCount N N q - chenCentrePrimeAPCount N N q =
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q +
      ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ) -
      (chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
        chenCentrePrimeAPCount N N q) := by
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _ => 1) N q =
      chenPrimeAPCount N N q := by
    simp [finiteCongruenceMass, chenPrimeAPCount]
  rw [finitePrimitiveDiscrepancy, hAP, chenPrimePrefix_coprime_mass]
  ring

theorem sum_poly_eq_primitive_and_mean (W : PhysicalWeight) (N : ℕ) :
    (∑ n ∈ chenPrimeReceiverSource N, W.poly n) =
      ((chenPrimePrefix N).card : ℝ) * W.density + W.pp N - W.correction N := by
  classical
  have hrow (q : ℕ) :
      (∑ n ∈ chenPrimeReceiverSource N, if q ∣ n then W.rho q else 0) =
        W.rho q * (chenPrimeAPCount N N q - chenCentrePrimeAPCount N N q) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, chenPrimeReceiverSource_divisibility_fibre_card]
    rw [chenAdditivePrimeCarrier_AP_count]
    ring
  calc
    _ = ∑ q ∈ W.active, (∑ n ∈ chenPrimeReceiverSource N,
        if q ∣ n then W.rho q else 0) := by unfold PhysicalWeight.poly; rw [Finset.sum_comm]
    _ = ∑ q ∈ W.active, W.rho q *
        (chenPrimeAPCount N N q - chenCentrePrimeAPCount N N q) :=
      Finset.sum_congr rfl (fun q _ => hrow q)
    _ = ∑ q ∈ W.active, (((chenPrimePrefix N).card : ℝ) *
        (W.rho q / (Nat.totient q : ℝ)) +
        W.rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q -
        W.rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
          chenCentrePrimeAPCount N N q)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [actual_AP_eq_primitive_plus_total_mean_sub]
      ring
    _ = _ := by
      unfold PhysicalWeight.density PhysicalWeight.pp PhysicalWeight.correction
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The exact F075 deleted-prime cutoff agrees with the ordinary rough
predicate on a true receiver. No exception is removed from the count. -/
theorem receiver_rough_iff_original_deleted_prime_test
    {N n : ℕ} (z : ℝ) (hn : n ∈ chenPrimeReceiverSource N) :
    ChenPrimeRough z n ↔
      ∀ q : ℕ, q.Prime ∧ ¬q ∣ N ∧ (q : ℝ) < z → ¬(q : ℤ) ∣ (n : ℤ) := by
  constructor
  · intro h q hq hd
    have hqn : q ∣ n := by exact_mod_cast hd
    exact (not_lt_of_ge (h q hq.1 hqn)) hq.2.2
  · intro h q hp hqn
    by_contra hh
    have hqN : ¬q ∣ N := hp.coprime_iff_not_dvd.mp
      ((chenPrimeReceiverSource_data hn).2.2.of_dvd_left hqn)
    exact h q ⟨hp, hqN, lt_of_not_ge hh⟩ (by exact_mod_cast hqn)

/-- The current carrier can discard exactly the zero-coefficient words. -/
theorem sum_filter_active_rho_mul
    (S : Finset ℕ) (rho f : ℕ → ℝ) :
    (∑ q ∈ S.filter (fun q => rho q ≠ 0), rho q * f q) =
      ∑ q ∈ S, rho q * f q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : rho q = 0 <;> simp [h]

/-- The admissible physical minorant is needed only on actual receivers;
the support and error still come from the identical rho. -/
theorem main_and_signed_le_sifted
    (W : PhysicalWeight) (N : ℕ) (z : ℝ)
    (hMinor : ∀ n ∈ chenPrimeReceiverSource N,
      W.poly n ≤ if ChenPrimeRough z n then (1 : ℝ) else 0) :
    ((chenPrimePrefix N).card : ℝ) * W.density + W.pp N - W.correction N ≤
      ((chenSiftedPrimeSource N z).card : ℝ) := by
  classical
  rw [← sum_poly_eq_primitive_and_mean]
  calc
    _ ≤ ∑ n ∈ chenPrimeReceiverSource N, if ChenPrimeRough z n then (1 : ℝ) else 0 :=
      Finset.sum_le_sum hMinor
    _ = _ := by
      rw [chenSiftedPrimeSource_eq_rough_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

-- The old sublinear cost uses the stronger reciprocal totient theorem.
-- For the already fixed 299/500 exponent the elementary cap below is
-- sufficient and needs no additional project import.
private theorem primeDivisorCount_le_log_of_le {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    chenPrimeDivisorCount N k ≤ Real.log (N : ℝ) / Real.log 2 := by
  classical
  have hsub : (chenPrimePrefix N).filter (fun p => p ∣ k) ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨hp, hpk⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_chenPrimePrefix.mp hp).2, hpk, hk.ne'⟩
  have hcard : chenPrimeDivisorCount N k ≤ (k.primeFactors.card : ℝ) := by
    unfold chenPrimeDivisorCount
    exact_mod_cast Finset.card_le_card hsub
  have hpow : (2 : ℝ) ^ k.primeFactors.card ≤ (k : ℝ) :=
    chen_pow_primeFactors_card_le hk.ne' (by norm_num)
      (fun p hp _ => by exact_mod_cast hp.two_le)
  have hkNR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have hlog := Real.log_le_log
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ k.primeFactors.card)
    (hpow.trans hkNR)
  rw [Real.log_pow] at hlog
  exact hcard.trans ((le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog)

private theorem centreAP_le_divisor (N q : ℕ) :
    chenCentrePrimeAPCount N N q ≤ chenPrimeDivisorCount N N := by
  classical
  have hsub :
      (chenPrimePrefix N).filter (fun p => Nat.ModEq q p N ∧ p ∣ N) ⊆
        (chenPrimePrefix N).filter (fun p => p ∣ N) := by
    intro p hp
    obtain ⟨hp, _, hpd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hpd⟩
  unfold chenCentrePrimeAPCount chenPrimeDivisorCount
  exact_mod_cast Finset.card_le_card hsub

theorem correction_le_of_active
    (W : PhysicalWeight) {N Q : ℕ} (hN : 0 < N) (hQN : Q ≤ N)
    (hActive : W.active ⊆ Finset.Icc 1 Q) (hBound : ∀ q ∈ W.active, |W.rho q| ≤ 1) :
    W.correction N ≤ (2 / Real.log 2) * (Q : ℝ) * Real.log (N : ℝ) := by
  classical
  let B := Real.log (N : ℝ) / Real.log 2
  have hB : 0 ≤ B := div_nonneg (Real.log_natCast_nonneg N)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hcentre := primeDivisorCount_le_log_of_le hN (le_refl N)
  have hterm (q : ℕ) (hq : q ∈ W.active) :
      W.rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
        chenCentrePrimeAPCount N N q) ≤ 2 * B := by
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp (hActive hq)
    have hqpos : 0 < q := by omega
    have hφ : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.totient_pos.mpr hqpos))
    have hd : 0 ≤ chenPrimeDivisorCount N q := by unfold chenPrimeDivisorCount; positivity
    have hc : 0 ≤ chenCentrePrimeAPCount N N q := by unfold chenCentrePrimeAPCount; positivity
    have hD := primeDivisorCount_le_log_of_le hqpos (hqQ.trans hQN)
    have hC := (centreAP_le_divisor N q).trans hcentre
    change chenPrimeDivisorCount N q ≤ B at hD
    change chenCentrePrimeAPCount N N q ≤ B at hC
    have hρ := (le_abs_self (W.rho q)).trans (hBound q hq)
    have hx := div_le_self hd hφ
    calc
      _ ≤ 1 * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
          chenCentrePrimeAPCount N N q) :=
        mul_le_mul_of_nonneg_right hρ (add_nonneg
          (div_nonneg hd (Nat.cast_nonneg _)) hc)
      _ ≤ _ := by simpa only [one_mul] using (show
          chenPrimeDivisorCount N q / (Nat.totient q : ℝ) +
            chenCentrePrimeAPCount N N q ≤ 2 * B by linarith only [hx, hD, hC])
  have hcard : (W.active.card : ℝ) ≤ (Q : ℝ) := by
    have hc : W.active.card ≤ Q := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hActive
    exact_mod_cast hc
  calc
    _ ≤ ∑ q ∈ W.active, 2 * B := Finset.sum_le_sum hterm
    _ = (W.active.card : ℝ) * (2 * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [B]; ring

theorem eventually_correction_paid (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, ∀ (W : PhysicalWeight) (Q : ℕ),
      (Q : ℝ) ≤ (N : ℝ) ^ (299 / 500 : ℝ) →
      W.active ⊆ Finset.Icc 1 Q → (∀ q ∈ W.active, |W.rho q| ≤ 1) →
      W.correction N ≤ eta * singularNormalization N := by
  filter_upwards [eventually_powerLog_le_singularNormalization
    (2 / Real.log 2) (299 / 500) 1 (by norm_num) eta heta,
    eventually_ge_atTop (1 : ℕ)] with N hBudget hN
  intro W Q hQ hActive hBound
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP : (N : ℝ) ^ (299 / 500 : ℝ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNr (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  have hQN : Q ≤ N := by exact_mod_cast hQ.trans hP
  have hC := correction_le_of_active W (by omega) hQN hActive hBound
  have hTop : (2 / Real.log 2) * (Q : ℝ) * Real.log (N : ℝ) ≤
      (2 / Real.log 2) * (N : ℝ) ^ (299 / 500 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ (by positivity)) (Real.log_natCast_nonneg N)
  exact hC.trans (hTop.trans (by simpa only [pow_one] using hBudget))


/-- Named ordinary prime number theorem for the original inclusive prefix.
The historical provider is the nine-line specialization of the proved real
PNT in P5U6ManuscriptPhysical.lean; this is not a sieve/count assumption. -/
def PrimePrefixPNT : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
    |((chenPrimePrefix N).card : ℝ) - (N : ℝ) / Real.log (N : ℝ)| ≤
      e * ((N : ℝ) / Real.log (N : ℝ))

def ActualCutoffA (N : ℕ) : ℝ := (N : ℝ) ^ (417 / 5000 : ℝ)
def ActualCutoffH (N : ℕ) : ℝ := (N : ℝ) ^ (19 / 125 : ℝ)

/-- One declared instance of the genuine lower source. Q only bounds
the active modulus corrections; it does not replace either physical
level. The two primitive errors and the density both use those same
two records. This statement does not mention Upsilon or D12. -/
def ActualStartPhysicalInput (g : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ Wa Wh : ℕ → PhysicalWeight,
    ∀ᶠ N : ℕ in atTop, Even N →
      (∀ n ∈ chenPrimeReceiverSource N,
        (Wa N).poly n ≤ if ChenPrimeRough (ActualCutoffA N) n then (1 : ℝ) else 0) ∧
      (∀ n ∈ chenPrimeReceiverSource N,
        (Wh N).poly n ≤ if ChenPrimeRough (ActualCutoffH N) n then (1 : ℝ) else 0) ∧
      (∀ q ∈ (Wa N).active, |(Wa N).rho q| ≤ 1) ∧
      (∀ q ∈ (Wh N).active, |(Wh N).rho q| ≤ 1) ∧
      ((g - d) * (singularSeries N / Real.log (N : ℝ)) ≤
        3 * (Wa N).density + (Wh N).density) ∧
      (-d * singularNormalization N ≤ 3 * (Wa N).pp N + (Wh N).pp N) ∧
      ∃ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (299 / 500 : ℝ) ∧
        (Wa N).active ⊆ Finset.Icc 1 Q ∧ (Wh N).active ⊆ Finset.Icc 1 Q

/-- True actual two-start count transport. Use the original F075 rho
witnesses and d095 sharp primitive PP to instantiate the separate input
fields. The compiler's exact external source realization still needs the
typed d095 provider; it is not claimed by this warm logical bridge. -/
theorem eventually_grouped_start_lower
    {g : ℝ} (hg : 0 < g) (hPNT : PrimePrefixPNT)
    (hSource : ActualStartPhysicalInput g) :
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, Even N →
      (g - e) * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  intro e he
  let d := min (g / 2) (e / 8)
  let r := min (1 : ℝ) (e / (8 * g))
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd8 : d ≤ e / 8 := min_le_right _ _
  have hdg : 0 ≤ g - d := by
    have hx : d ≤ g / 2 := min_le_left _ _
    linarith
  have hr : 0 < r := lt_min zero_lt_one (div_pos he (by positivity))
  have hrg : r * g ≤ e / 8 := by
    have hx : r ≤ e / (8 * g) := min_le_right _ _
    have hb := (le_div_iff₀ (by positivity : 0 < 8 * g)).mp hx
    linarith only [hb]
  have hd4 : 0 < d / 4 := by positivity
  obtain ⟨Wa, Wh, hSrc⟩ := hSource d hd
  filter_upwards [hSrc, hPNT r hr, eventually_correction_paid (d / 4) hd4]
    with N hS hPi hCost
  intro hEven
  obtain ⟨hMinA, hMinH, hNormA, hNormH, hDensity, hPP, Q, hQ, hAa, hAh⟩ := hS hEven
  have hA := main_and_signed_le_sifted (Wa N) N (ActualCutoffA N) hMinA
  have hH' := main_and_signed_le_sifted (Wh N) N (ActualCutoffH N) hMinH
  change _ ≤ ((chenSiftedPrimeSource N ((N : ℝ) ^ (417 / 5000 : ℝ))).card : ℝ) at hA
  change _ ≤ ((chenSiftedPrimeSource N ((N : ℝ) ^ (19 / 125 : ℝ))).card : ℝ) at hH'
  rw [← currentChenUpsilon1_eq_actual_sifted_card N hEven] at hA
  rw [← currentChenUpsilon2_eq_actual_sifted_card N hEven] at hH'
  have hCa := hCost (Wa N) Q hQ hAa hNormA
  have hCh := hCost (Wh N) Q hQ hAh hNormH
  let p := ((chenPrimePrefix N).card : ℝ)
  let m := (N : ℝ) / Real.log (N : ℝ)
  let s := singularSeries N / Real.log (N : ℝ)
  let H := singularNormalization N
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hs : 0 ≤ s := div_nonneg (singularSeries_pos N).le (Real.log_natCast_nonneg N)
  have hms : m * s = H := by
    simp only [m, s, H, singularNormalization, div_eq_mul_inv, pow_two, mul_inv_rev]
    ring
  have hH : 0 ≤ H := by
    unfold H singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hpLo : (1 - r) * m ≤ p := by
    have hπ := (abs_le.mp hPi).1
    change -(r * m) ≤ p - m at hπ
    linarith only [hπ]
  have hpS : (1 - r) * H ≤ p * s := by
    have h := mul_le_mul_of_nonneg_right hpLo hs
    rw [mul_assoc, hms] at h
    exact h
  have hCoeff : g - d - r * g ≤ (1 - r) * (g - d) := by
    nlinarith only [mul_nonneg hr.le hd.le]
  have hD : (g - d - r * g) * H ≤ p * (3 * (Wa N).density + (Wh N).density) := by
    calc
      _ ≤ ((1 - r) * (g - d)) * H := mul_le_mul_of_nonneg_right hCoeff hH
      _ = ((1 - r) * H) * (g - d) := by ring
      _ ≤ (p * s) * (g - d) := mul_le_mul_of_nonneg_right hpS hdg
      _ = p * ((g - d) * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDensity hp
  change (g - e) * H ≤ _
  change p * (Wa N).density + (Wa N).pp N - (Wa N).correction N ≤ _ at hA
  change p * (Wh N).density + (Wh N).pp N - (Wh N).correction N ≤ _ at hH'
  change -d * H ≤ _ at hPP
  change (Wa N).correction N ≤ (d / 4) * H at hCa
  change (Wh N).correction N ≤ (d / 4) * H at hCh
  nlinarith only [hD, hPP, hA, hH', hCa, hCh,
    mul_le_mul_of_nonneg_right hd8 hH, mul_le_mul_of_nonneg_right hrg hH,
    mul_nonneg he.le hH]

end

end ImbalancedChen.S1WarmStarts
