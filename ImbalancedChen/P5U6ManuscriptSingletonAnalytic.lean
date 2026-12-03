import ImbalancedChen.P5U6ManuscriptSeedCount
import ImbalancedChen.P2EnhancedSingletonCommonBetaShort

/-! The ordinary main term for the three negative W2 windows on the actual
sixth-row prefixes. One classical estimate covers all their short moduli,
with each coefficient evaluated at its own original row level. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P5CausalPrimeCorrectionPayment (cutoff)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneManuscript (manuscriptSingle)
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P2EnhancedSingletonSignedAP (singletonRetainEven singletonCommonBetaRemainder
  exists_three_negative_singletons_common_beta common_beta_short_marked_singleton_log_saving_on_windows)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

def manuscriptWSeedSingletonAPPartAt (N : ℕ) (beta : ℝ) (t : ℕ × ℕ) (q : ℕ)
    (zAt : Fin 3 → ℕ → ℝ) (keep : ℕ → Prop)
    [DecidablePred keep] : ℝ :=
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let z := seedCutoff Q b (227 / 50)
  let w := (N : ℝ) ^ (beta ^ 2)
  let L := (N : ℝ) ^ beta
  let cap := Nat.ceil (cutoff N)
  ∑ i : Fin 3, ∑ p ∈ primeWindow (b * N) z (seedCutoff Q b (![11 / 5, 29 / 10, 61 / 25] i)),
    let R := Q / ((b * p : ℕ) : ℝ)
    let y := zAt i p
    ∑ e ∈ actualLowerSmallRoughModuli (singletonRetainEven R) ((b * p) * N) cap w y,
      if keep ((b * p) * e) then
        actualLowerSmallRoughRho (singletonRetainEven R) ((b * p) * N) cap w y L e *
          primeAPError N ((b * p) * e) N else 0

private def singletonAPPart (N : ℕ) (beta : ℝ) (t : ℕ × ℕ) (q : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : ℝ :=
  manuscriptWSeedSingletonAPPartAt N beta t q
    (fun _ _ => seedCutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (227 / 50)) keep

/-- The signed long remainder of the three negative singleton windows,
with their original common-beta coefficients at the actual row level. -/
def manuscriptWSeedSingletonLong (N : ℕ) (beta D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  singletonAPPart N beta t q (fun m => panModulusCutoff N D < m)

theorem exists_manuscriptWSeedSingletonAPPart_short_paid (beta delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop)
      (zAt : (ℕ × ℕ) → ℕ → Fin 3 → ℕ → ℝ),
      |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedSingletonAPPartAt N beta t q (zAt t q) (fun m => m ≤ panModulusCutoff N D)| ≤
        delta * singularNormalization N := by
  let eta : ℝ := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨D, hD, C, _, hshort⟩ := common_beta_short_marked_singleton_log_saving_on_windows
    (ι := Σ _ : ℕ × ℕ, ℕ) (rank := 3) (beta := beta) (W := 1) (U := 3)
    heta zero_le_one (by norm_num)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), hshort,
    hlogTop.eventually (eventually_ge_atTop (C / (delta * twinPrimeConstant)))]
    with N hN1 hshortN hlogReserve
  intro E zAt
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  let cap := Nat.ceil (cutoff N)
  let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N
  let cut (t : ℕ × ℕ) (q : ℕ) := seedCutoff (Q t) (B t q)
  let short (t : ℕ × ℕ) (q : ℕ) :=
    manuscriptWSeedSingletonAPPartAt N beta t q (zAt t q) (fun m => m ≤ panModulusCutoff N D)
  let S := (manuscriptRows N E).sigma (manuscriptWSeedPrimes N)
  let labelB (j : Σ _ : ℕ × ℕ, ℕ) := B j.1 j.2
  let labelQ (j : Σ _ : ℕ × ℕ, ℕ) := Q j.1
  let slot (j : Σ _ : ℕ × ℕ, ℕ) : Fin 3 → ℕ := ![j.1.1, j.1.2, j.2]
  have hslot : Function.Injective slot := by
    rintro ⟨⟨p₁, p₂⟩, q⟩ ⟨⟨r₁, r₂⟩, s⟩ h
    have h₁ : p₁ = r₁ := congrFun h 0
    have h₂ : p₂ = r₂ := congrFun h 1
    have h₃ : q = s := congrFun h 2
    subst r₁ r₂ s
    rfl
  have htuple (j : Σ _ : ℕ × ℕ, ℕ) (hj : j ∈ S) : ∀ i : Fin 3, (slot j i).Prime ∧ (slot j i).Coprime N := by
    obtain ⟨ht, hq⟩ := Finset.mem_sigma.mp hj
    exact manuscriptWSeed_prefix_prime_coprime hN1 ht hq
  have hprod (j : Σ _ : ℕ × ℕ, ℕ) : ∏ i, slot j i = labelB j := by
    simp only [slot, labelB, B, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_assoc]
  have hshortBound : |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, short t q| ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
    have h := hshortN cap labelQ
      (fun j i => primeWindow (labelB j * N) (cut j.1 j.2 (227 / 50)) (cut j.1 j.2 (args i)))
      (fun j => zAt j.1 j.2) S labelB (fun _ => 1) slot hslot.injOn
      (fun j _ => hprod j) (fun j hj i => (htuple j hj i).1) (fun j hj => by
        rw [← hprod j, Nat.coprime_fintype_prod_left_iff]
        exact fun i => (htuple j hj i).2) (fun j hj i => by
        obtain ⟨ht, hq⟩ := Finset.mem_sigma.mp hj
        obtain ⟨hB, _, _, hprime, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
        apply hprime
        refine Nat.mem_primeFactors.mpr ⟨(htuple j hj i).1, ?_, hB.ne'⟩
        change slot j i ∣ labelB j
        rw [← hprod j]
        exact Finset.dvd_prod_of_mem (slot j) (Finset.mem_univ i)) (fun j hj => by
        obtain ⟨ht, hq⟩ := Finset.mem_sigma.mp hj
        exact fun i p hp => by
          obtain ⟨hp, hc, hlo, _⟩ := mem_primeWindow.mp hp
          exact ⟨hp, hc, ((manuscriptWSeed_comparison_admitted hN1 ht hq).2.2.2.2.1).trans hlo⟩)
      (fun _ _ => by norm_num)
    dsimp only [S] at h
    rw [Finset.sum_sigma] at h
    simp only [one_mul, Real.rpow_ofNat] at h
    exact h
  have hreserve : C * (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ delta * singularNormalization N := by
    have hcoef := (div_le_iff₀ (mul_pos hdelta twinPrimeConstant_pos)).mp hlogReserve
    have hcoef' : C / Real.log (N : ℝ) ≤ delta * twinPrimeConstant := by
      apply (div_le_iff₀ hlog).mpr
      simpa only [mul_comm] using hcoef
    calc
      _ = (C / Real.log (N : ℝ)) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
        rw [pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (delta * twinPrimeConstant) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef' (by positivity)
      _ = delta * (twinPrimeConstant * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) hdelta.le
  exact hshortBound.trans hreserve

/-- The actual W2 windows supply their ordinary lower means and one global
short-modulus error. Only the signed long remainder is left in this
estimate. Its coefficients are those used to obtain the same means. -/
theorem exists_manuscriptWSeed_negative_singletons_with_long_remainder
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
        let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
        ((∑ i, singletonBase (227 / 50) (args i)) - epsilon) *
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            manuscriptWSeedSingletonLong N beta D t q) - delta * singularNormalization N ≤
          ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            let b := t.1 * t.2 * q
            let cut := seedCutoff (manuscriptPrimeLevel N t) b
            ∑ i, manuscriptSingle N b (cut (227 / 50)) (cut (args i)) := by
  let eta : ℝ := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨beta, hb, hb8, hbMax, hbEta, T, hT, hcount⟩ :=
    exists_three_negative_singletons_common_beta (ι := Unit) heta heps hMax
  obtain ⟨D, hD, hshort⟩ := exists_manuscriptWSeedSingletonAPPart_short_paid beta delta hdelta
  refine ⟨beta, hb, hb8, hbMax, hbEta, D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop T, hshort] with N hN hshortN
  intro hEven E
  have hN1 : 1 < N := by have := hT.trans hN; omega
  let cap := Nat.ceil (cutoff N)
  let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
  let K := (∑ i, singletonBase (227 / 50) (args i)) - epsilon
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N
  let cut (t : ℕ × ℕ) (q : ℕ) := seedCutoff (Q t) (B t q)
  let theta (t : ℕ × ℕ) (q : ℕ) := Theta N (Q t) {B t q} (fun _ => 1)
  let short (t : ℕ × ℕ) (q : ℕ) := singletonAPPart N beta t q (fun m => m ≤ panModulusCutoff N D)
  let long := manuscriptWSeedSingletonLong N beta D
  let count (t : ℕ × ℕ) (q : ℕ) :=
    ∑ i, manuscriptSingle N (B t q) (cut t q (227 / 50)) (cut t q (args i))
  have hargs (i : Fin 3) : 2 ≤ args i ∧ args i ≤ 227 / 50 ∧ 2 ≤ (227 / 50 : ℝ) * (1 - 1 / args i) := by
    fin_cases i <;> norm_num [args]
  have hlocal (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
      K * theta t q + (short t q + long t q) ≤ count t q := by
    obtain ⟨hB, hR, hQN, hprime, hmin, hmax⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
    have h := hcount N cap hN hEven (Q t) (227 / 50) args {()} (fun _ => B t q) (fun _ => 1)
      hQN (by norm_num) hargs (fun _ _ => ⟨hB, zero_le_one, hR⟩)
      (fun _ _ => ⟨hmin, hmax.trans (Nat.le_ceil _)⟩) (fun _ _ => hprime)
    have hsplit : (∑ i, ∑ p ∈ primeWindow (B t q * N) (cut t q (227 / 50)) (cut t q (args i)),
        singletonCommonBetaRemainder N (B t q * p) cap ((N : ℝ) ^ (beta ^ 2))
          (cut t q (227 / 50)) (Q t / ((B t q * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)) =
        short t q + long t q := by
      simp only [short, long, manuscriptWSeedSingletonLong, singletonAPPart, manuscriptWSeedSingletonAPPartAt, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      unfold singletonCommonBetaRemainder
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : t.1 * t.2 * q * p * e ≤ panModulusCutoff N D
      · simp only [if_pos he, if_neg (not_lt_of_ge he), add_zero]
        rfl
      · simp only [if_neg he, if_pos (lt_of_not_ge he), zero_add]
        rfl
    rw [← hsplit]
    simpa only [Finset.sum_singleton, one_mul, count, K, theta, Theta] using h
  have hmain : K * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, theta t q) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, short t q) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, long t q) ≤
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, count t q := by
    simp only [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun q hq => hlocal t ht q hq
  change K * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, theta t q) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, long t q) -
      delta * singularNormalization N ≤
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, count t q
  have hpaid : |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, short t q| ≤
      delta * singularNormalization N := hshortN E (fun t q _ _ => cut t q (227 / 50))
  linarith only [hmain, (abs_le.mp hpaid).1]

open P2EnhancedTwentyOneTrimError (cleanCount) in
open P2EnhancedTwentyOneManuscript (manuscriptPair) in
open P2EnhancedTwentyOneManuscriptWords (manuscriptSwitched) in
/-- The positive occurrences in the original twenty-one-term seed cost. -/
def manuscriptWSeedPositiveTerms (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let b := t.1 * t.2 * q
  let z := seedCutoff (manuscriptPrimeLevel N t) b
  let z₀ := z (227 / 50)
  let z₁ := z (353 / 100)
  let z₂ := z (29 / 10)
  let z₃ := z (61 / 25)
  let z₄ := z (11 / 5)
  4 * cleanCount N b b z₀ + cleanCount N b b z₁ +
    manuscriptPair N b z₀ z₂ z₀ z₂ + manuscriptPair N b z₀ z₁ z₂ z₃ +
    manuscriptSwitched N b z₀ z₁ z₂ z₃ z₄

/-- The ordinary negative-window estimates enter the actual sixth lower
count. The remaining positive occurrences are literal, and the signed
long remainder still carries the same physical coefficients. -/
theorem exists_manuscriptRows_lower_of_negative_singleton_means
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := ∑ i, singletonBase (227 / 50) (args i)
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedPositiveTerms N t q) -
        (base - epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) -
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedSingletonLong N beta D t q)) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, D, hD, hnegative⟩ :=
    exists_manuscriptWSeed_negative_singletons_with_long_remainder (epsilon / 2) (5 * delta / 2) betaMax
      (half_pos heps) (by positivity) hMax
  refine ⟨beta, hb, hb8, hbMax, hbEta, D, hD, ?_⟩
  filter_upwards [hnegative, eventually_manuscriptRows_lower_of_clean_seed (epsilon / 2) (delta / 2)
    (half_pos heps) (half_pos hdelta)] with N hnegativeN hseed
  intro hEven E
  let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
  let theta (t : ℕ × ℕ) (q : ℕ) := Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  let neg (t : ℕ × ℕ) (q : ℕ) :=
    let cut := seedCutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q)
    ∑ i, manuscriptSingle N (t.1 * t.2 * q) (cut (227 / 50)) (cut (args i))
  have hsplit : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        (manuscriptWSeedTwentyOne N t q + (epsilon / 2) * theta t q)) =
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedPositiveTerms N t q) -
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, neg t q) +
        (epsilon / 2) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, theta t q) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro q _
    simp only [manuscriptWSeedTwentyOne, manuscriptWSeedPositiveTerms, neg, args,
      P2EnhancedTwentyOneManuscript.manuscriptLocal, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    ring
  have hc := hseed hEven E
  dsimp only at hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsplit] at hc
  have hn := hnegativeN hEven E
  change ((∑ i, singletonBase (227 / 50) (args i)) - epsilon / 2) *
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, theta t q) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedSingletonLong N beta D t q) -
        (5 * delta / 2) * singularNormalization N ≤
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, neg t q at hn
  dsimp only
  linarith only [hc, hn]

end

end ImbalancedChen.P5U6CausalLevelGeometry
