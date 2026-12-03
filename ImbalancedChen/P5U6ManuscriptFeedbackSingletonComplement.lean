import ImbalancedChen.P5U6ManuscriptFeedbackCounts
import ImbalancedChen.P5U6ManuscriptSingletonAnalytic

/-! The common-beta signed error on the actual outer counts of the
three negative W2 complements. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P5CausalPrimeCorrectionPayment (cutoff)
open P2EnhancedSingletonSignedAP (singletonCommonBetaRemainder exists_singleton_common_beta_log_child_lower)
open P2EnhancedSingletonBaseIntegral (childArg singletonBase singleton_prime_multiplier)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedNegativeSingletonBase (atomTheta_insertion native_singleton_le_clean_at_cutoffs
  exists_singleton_trim_theta_budget)
open P2EnhancedSingletonNativeLower (atomTheta)
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

/-- The outer cutoff is lowered to the original Buchstab comparison
only where actual feedback children were extracted. -/
def manuscriptWSeedSingletonFeedbackCutoff (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (p : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  if p ∈ (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding then
    seedCutoff Q (B * p) (16 / 5)
  else seedCutoff Q B (227 / 50)

/-- The original common-beta coefficients at the two actual outer
cutoffs, summed only over complete moduli above the classical cutoff. -/
def manuscriptWSeedSingletonFeedbackLong (N : ℕ) (beta D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  manuscriptWSeedSingletonAPPartAt N beta t q (manuscriptWSeedSingletonFeedbackCutoff N t q)
    (fun m => panModulusCutoff N D < m)

/-- On the original three outer windows, classical BV pays the short
range of the signed common-beta error at both actual cutoffs. The long
sum has the same labels, native level and coefficients. -/
theorem exists_manuscriptWSeed_singleton_feedback_AP_sub_long_le
    (beta delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |(∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let B := t.1 * t.2 * q
        let Q := manuscriptPrimeLevel N t
        let z := seedCutoff Q B (227 / 50)
        let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
        ∑ j : Fin 3, ∑ p ∈ primeWindow (B * N) z (seedCutoff Q B (args j)),
          singletonCommonBetaRemainder N (B * p) (Nat.ceil (cutoff N)) ((N : ℝ) ^ (beta ^ 2))
            (manuscriptWSeedSingletonFeedbackCutoff N t q j p)
            (Q / ((B * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)) -
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedSingletonFeedbackLong N beta D t q)| ≤ delta * singularNormalization N := by
  obtain ⟨D, hD, hshort⟩ := exists_manuscriptWSeedSingletonAPPart_short_paid beta delta hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort] with N hshort
  intro E
  let short (t : ℕ × ℕ) (q : ℕ) :=
    manuscriptWSeedSingletonAPPartAt N beta t q (manuscriptWSeedSingletonFeedbackCutoff N t q)
      (fun m => m ≤ panModulusCutoff N D)
  let long := manuscriptWSeedSingletonFeedbackLong N beta D
  have hpart (t : ℕ × ℕ) (q : ℕ) :
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let z := seedCutoff Q B (227 / 50)
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      (∑ j : Fin 3, ∑ p ∈ primeWindow (B * N) z (seedCutoff Q B (args j)),
        singletonCommonBetaRemainder N (B * p) (Nat.ceil (cutoff N)) ((N : ℝ) ^ (beta ^ 2))
          (manuscriptWSeedSingletonFeedbackCutoff N t q j p)
          (Q / ((B * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)) = short t q + long t q := by
    simp only [short, long, manuscriptWSeedSingletonFeedbackLong, manuscriptWSeedSingletonAPPartAt,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    unfold singletonCommonBetaRemainder
    apply Finset.sum_congr rfl
    intro e _
    by_cases hm : t.1 * t.2 * q * p * e ≤ panModulusCutoff N D
    · simp only [if_pos hm, if_neg (not_lt_of_ge hm), add_zero]
    · simp only [if_neg hm, if_pos (lt_of_not_ge hm), zero_add]
  simp only [hpart, Finset.sum_add_distrib]
  change |(∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, short t q) +
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, long t q) -
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, long t q)| ≤ _
  rw [add_sub_cancel_right]
  exact hshort E (manuscriptWSeedSingletonFeedbackCutoff N)

/-- The extracted inner mass at a marked outer prime, at its original
total level. It vanishes on labels without an extracted child. -/
def manuscriptWSeedSingletonFeedbackFibreMass (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (p : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let d := B * p
  if p ∈ (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding then
    ∑ s ∈ primeWindow (N * d) (seedCutoff Q d (16 / 5)) (seedCutoff Q B (227 / 50)),
      Theta N Q {d * s} (fun _ => 1)
  else 0

/-- Both original outer cutoffs admit one common lower coefficient.
On a selected label the increase in its ordinary lower main term
pays the actual inner feedback mass. -/
theorem exists_manuscriptWSeed_singleton_feedback_outer_native_lower
    (epsilon betaMax : ℝ) (heps : 0 < epsilon) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
      ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
        ∀ q ∈ manuscriptWSeedPrimes N t, ∀ (j : Fin 3),
        let B := t.1 * t.2 * q
        let Q := manuscriptPrimeLevel N t
        let z := seedCutoff Q B (227 / 50)
        let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
        ∀ p ∈ primeWindow (B * N) z (seedCutoff Q B (args j)),
        let d := B * p
        let R := Q / (d : ℝ)
        let y := manuscriptWSeedSingletonFeedbackCutoff N t q j p
        let g := childArg (Q / (B : ℝ)) (227 / 50) p
        (N : ℝ) ^ (a / (2 * (227 / 50))) ≤ y ∧ y ≤ z ∧
        (Real.log (g - 1) - epsilon) * Theta N Q {d} (fun _ => 1) +
          manuscriptWSeedSingletonFeedbackFibreMass N t q j p +
          singletonCommonBetaRemainder N d (Nat.ceil (cutoff N)) ((N : ℝ) ^ (beta ^ 2)) y R
            ((N : ℝ) ^ beta) ≤ (sieveCount N d (d * N) y : ℝ) := by
  let eta : ℝ := a / (2 * (227 / 50))
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨beta, hb, hb8, hbMax, hbEta, T, hT, hnative⟩ :=
    exists_singleton_common_beta_log_child_lower heta (half_pos heps) hMax
  refine ⟨beta, hb, hb8, hbMax, hbEta, ?_⟩
  filter_upwards [eventually_ge_atTop T,
    eventually_manuscriptWSeed_singleton_feedback_fibre_theta_le (epsilon / 2) (half_pos heps)]
    with N hTN hmass
  intro he E t ht q hq j B Q z args p hp d R y g
  have hN : 4 ≤ N := hT.trans hTN
  have hN1 : 1 < N := by omega
  let U := Q / (B : ℝ)
  let selected := (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding
  let s : ℝ := if p ∈ selected then 16 / 5 else g
  obtain ⟨hB, hU, hQN, _, hzN, hzCap⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  obtain ⟨hpp, _, hpl, hph⟩ := mem_primeWindow.mp hp
  have hg : 2 ≤ g ∧ g ≤ 4 := by
    have hj : 2 ≤ args j ∧ args j ≤ 227 / 50 ∧ 2 ≤ (227 / 50 : ℝ) * (1 - 1 / args j) := by
      fin_cases j <;> norm_num [args]
    exact P2EnhancedSingletonBaseIntegral.child_arg_bounds hU hj.1 hj.2.1 (by norm_num) hj.2.2
      (mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right _, hpl, hph⟩)
  have hd : 0 < d := Nat.mul_pos hB hpp.pos
  have hU0 := zero_lt_one.trans hU
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hRq : R = U / (p : ℝ) := by simp only [R, d, Nat.cast_mul, U, div_div]
  have hR0 : 0 < R := hRq.symm ▸ div_pos hU0 hp0
  have hz0 : 0 < z := Real.rpow_pos_of_pos hU0 _
  have hlogz : Real.log z = Real.log U / (227 / 50) := by
    change Real.log (U ^ (1 / (227 / 50 : ℝ))) = _
    rw [Real.log_rpow hU0]
    ring
  have hlogz0 : 0 < Real.log z := by
    rw [hlogz]
    exact div_pos (Real.log_pos hU) (by norm_num)
  have hlogR : Real.log R = g * Real.log z := by
    rw [hRq, Real.log_div hU0.ne' hp0.ne', hlogz]
    change _ = ((227 / 50) * (1 - Real.log (p : ℝ) / Real.log U)) * (Real.log U / (227 / 50))
    calc
      _ = (1 - Real.log (p : ℝ) / Real.log U) * Real.log U := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (Real.log_pos hU).ne']
      _ = _ := by ring
  have hR : 1 < R := (Real.log_pos_iff hR0.le).mp (hlogR.symm ▸ mul_pos (by linarith only [hg.1]) hlogz0)
  have hdN : d ≤ N := by
    have h := (one_lt_div (Nat.cast_pos.mpr hd)).mp hR
    exact_mod_cast h.le.trans hQN
  have hRN : R ≤ N := P2EnhancedCollisionThetaPayment.residual_level_le_N hd hQN
  have hzPow : z = R ^ (1 / g) := by
    apply Real.log_injOn_pos hz0 (Real.rpow_pos_of_pos hR0 _)
    rw [Real.log_rpow hR0, hlogR, ← mul_assoc, one_div_mul_cancel (by linarith only [hg.1]), one_mul]
  have hselected (h : p ∈ selected) :
      ∃ r ∈ manuscriptWSeedSingletonFeedbackParents N t q j, r.val = p ∧ g ≤ 16 / 5 := by
    obtain ⟨r, hr, hrp⟩ := Finset.mem_map.mp h
    change r.val = p at hrp
    obtain ⟨pair, hpF, hf⟩ := Finset.mem_image.mp hr
    have hsup := (manuscriptWSeed_singleton_feedback_window hN1 ht hq hpF).1
    refine ⟨r, hr, hrp, ?_⟩
    have hpp : pair.1.val = p := congrArg Fin.val hf |>.trans hrp
    have hprod : P2EnhancedLowerPrimeChildCarriers.parentProduct [t.2, t.1, q] = B := by
      simp [P2EnhancedLowerPrimeChildCarriers.parentProduct, B]
      ac_rfl
    simpa only [P2EnhancedSeedSingletonPrimitive.profile, P2EnhancedSeedSingletonPrimitive.s0,
      P2EnhancedLowerPrimeChildCarriers.relativePrime, P2EnhancedLowerPrimeChildCarriers.residualLevel,
      hprod, hpp, childArg, g, U] using hsup
  have hs : 2 ≤ s ∧ s ≤ 4 ∧ g ≤ s := by
    by_cases hm : p ∈ selected
    · have hg' := (hselected hm).choose_spec.2.2
      simp only [s, if_pos hm]
      exact ⟨by norm_num, by norm_num, hg'⟩
    · simp only [s, if_neg hm]
      exact ⟨hg.1, hg.2, le_rfl⟩
  have hy : y = R ^ (1 / s) := by
    by_cases hm : p ∈ selected
    · have hc : p ∈ (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding := hm
      simp only [y, manuscriptWSeedSingletonFeedbackCutoff, if_pos hc, s, if_pos hm]
      rfl
    · have hc : p ∉ (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding := hm
      simpa only [y, manuscriptWSeedSingletonFeedbackCutoff, if_neg hc, s, if_neg hm] using hzPow
  have hyz : y ≤ z := by
    rw [hy, hzPow]
    exact Real.rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by linarith only [hg.1]) hs.2.2)
  have hyCap : y ≤ (Nat.ceil (cutoff N) : ℝ) := hyz.trans (hzCap.trans (Nat.le_ceil _))
  have hyLow : (N : ℝ) ^ eta ≤ y := by
    have hyPow : y = z ^ (g / s) := by
      rw [hy, hzPow, ← Real.rpow_mul hR0.le]
      congr 1
      field_simp [(by linarith only [hg.1] : g ≠ 0), (by linarith only [hs.1] : s ≠ 0)]
    have hhalf : (1 / 2 : ℝ) ≤ g / s := (le_div_iff₀ (by linarith only [hs.1])).mpr
      (by linarith only [hg.1, hs.2.1])
    calc
      _ = ((N : ℝ) ^ (a / (227 / 50))) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        congr 1
        unfold eta
        ring
      _ ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hzN (by norm_num)
      _ ≤ _ := by
        rw [hyPow]
        exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow (by exact_mod_cast hU.le) (by norm_num)) hhalf
  have harg : s = Real.log R / Real.log y := by
    rw [hy, Real.log_rpow hR0]
    field_simp [(Real.log_pos hR).ne', (by linarith only [hs.1] : s ≠ 0)]
  have hθ : atomTheta N d R = Theta N Q {d} (fun _ => 1) := by
    simp only [atomTheta, Theta, Finset.sum_singleton, one_mul]
    ring
  have hθ0 : 0 ≤ Theta N Q {d} (fun _ => 1) :=
    (Theta_pos hN Q {d} (fun _ => 1) (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hd)
      (fun _ _ => zero_le_one) (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hR)
      ⟨d, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hcount := hnative N d (Nat.ceil (cutoff N)) hTN he hd hdN y R s hyLow hyCap hR hRN harg hs.1 hs.2.1
  rw [hθ] at hcount
  refine ⟨hyLow, hyz, le_trans (add_le_add ?_ le_rfl) hcount⟩
  by_cases hm : p ∈ selected
  · obtain ⟨r, hr, hrp, _⟩ := hselected hm
    have hf := hmass he E t ht q hq j r hr
    rw [manuscriptWSeed_singleton_feedback_seconds_eq hN1 ht hq j hr] at hf
    have hprod : P2EnhancedLowerPrimeChildCarriers.parentProduct [t.2, t.1, q] = B := by
      simp [P2EnhancedLowerPrimeChildCarriers.parentProduct, B]
      ac_rfl
    have hf' : (∑ s' ∈ primeWindow (N * d) (seedCutoff Q d (16 / 5)) z, Theta N Q {d * s'} (fun _ => 1)) ≤
        (Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon / 2) * Theta N Q {d} (fun _ => 1) := by
      simpa only [P2EnhancedSeedSingletonPrimitive.profile, P2EnhancedSeedSingletonPrimitive.s0,
        P2EnhancedLowerPrimeChildCarriers.relativePrime, P2EnhancedLowerPrimeChildCarriers.residualLevel,
        hprod, hrp, childArg, g, U, d, z] using hf
    have hs' : s = (16 / 5 : ℝ) := if_pos hm
    have hfib : manuscriptWSeedSingletonFeedbackFibreMass N t q j p =
        ∑ s' ∈ primeWindow (N * d) (seedCutoff Q d (16 / 5)) z, Theta N Q {d * s'} (fun _ => 1) := if_pos hm
    rw [hfib, hs']
    rw [Real.log_div (by norm_num) (by linarith only [hg.1] : g - 1 ≠ 0)] at hf'
    have hconst : (16 / 5 : ℝ) - 1 = 11 / 5 := by norm_num
    rw [hconst]
    linarith only [hf']
  · have hs' : s = g := if_neg hm
    have hfib : manuscriptWSeedSingletonFeedbackFibreMass N t q j p = 0 := if_neg hm
    rw [hs', hfib, add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith only [heps]) hθ0


/-- The two negative outer counts, reindexed over their original prime window. -/
def manuscriptWSeedSingletonFeedbackOuterCount (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
  ∑ p ∈ primeWindow 1 (cut (227 / 50)) (cut (args j)),
    cleanCount N B (B * p) (manuscriptWSeedSingletonFeedbackCutoff N t q j p)

private theorem manuscriptWSeed_singleton_feedback_outer_count_eq {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 3) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let cut := seedCutoff Q B
    let A := manuscriptWSeedSingletonFeedbackParents N t q j
    manuscriptWSeedSingletonFeedbackOuterCount N t q j =
      (∑ r ∈ A, cleanCount N B (B * r.val) (seedCutoff Q (B * r.val) (16 / 5))) +
      ∑ p ∈ primeWindow 1 (cut (227 / 50)) (cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)) \ A.map Fin.valEmbedding, cleanCount N B (B * p) (cut (227 / 50)) := by
  intro B Q cut A
  let W := primeWindow 1 (cut (227 / 50)) (cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j))
  let D := A.map Fin.valEmbedding
  let f (p : ℕ) := cleanCount N B (B * p) (manuscriptWSeedSingletonFeedbackCutoff N t q j p)
  have hsub : D ⊆ W := by
    intro p hp
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeWindow.mp (manuscriptWSeed_singleton_feedback_parents_subset hN ht hq j hp)
    exact mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right _, hlo, hhi⟩
  change ∑ p ∈ W, f p = _
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · change ∑ p ∈ A.map Fin.valEmbedding, f p = _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r hr
    have hm : r.val ∈ D := Finset.mem_map.mpr ⟨r, hr, rfl⟩
    change cleanCount N B (B * r.val) (if r.val ∈ D then seedCutoff Q (B * r.val) (16 / 5)
      else cut (227 / 50)) = _
    rw [if_pos hm]
  · apply Finset.sum_congr rfl
    intro p hp
    have hm : p ∉ D := (Finset.mem_sdiff.mp hp).2
    change cleanCount N B (B * p) (if p ∈ D then seedCutoff Q (B * p) (16 / 5)
      else cut (227 / 50)) = _
    rw [if_neg hm]

/-- The ordinary lower means, the actual extracted mass and the exact
signed long AP all enter the real retained negative W2 cost. -/
theorem exists_manuscriptWSeed_singleton_feedback_remainder_upper
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
        let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ j : Fin 3, manuscriptWSeedSingletonFeedbackRemainder N t q j) ≤
        -(((∑ j, singletonBase (227 / 50) (args j)) - epsilon) *
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1))) -
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q * r.1.val * r.2.val} (fun _ => 1)) -
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedSingletonFeedbackLong N beta D t q) + delta * singularNormalization N := by
  let eta : ℝ := a / (2 * (227 / 50))
  let loss := min 1 (epsilon / 36)
  have heta : 0 < eta := by norm_num [eta, a]
  have hloss : 0 < loss := lt_min zero_lt_one (by positivity)
  obtain ⟨beta, hb, hb8, hbMax, hbEta, hnative⟩ :=
    exists_manuscriptWSeed_singleton_feedback_outer_native_lower loss betaMax hloss hMax
  obtain ⟨D, hD, hshort⟩ := exists_manuscriptWSeed_singleton_feedback_AP_sub_long_le beta (delta / 2)
    (half_pos hdelta)
  obtain ⟨T, hT, hmult⟩ := singleton_prime_multiplier heta (show 0 < epsilon / 6 by positivity)
  obtain ⟨Ttrim, _, htrimPaid⟩ := exists_singleton_trim_theta_budget heta (show 0 < epsilon / 6 by positivity)
  refine ⟨beta, hb, hb8, hbMax, hbEta, D, hD, ?_⟩
  filter_upwards [hnative, hshort, eventually_ge_atTop T, eventually_ge_atTop Ttrim,
    eventually_manuscriptWSeed_negative_feedback_inner_paid (delta / 2) (half_pos hdelta)]
    with N hnative hshort hNT hNTtrim hinner
  intro he E args
  have hN : 4 ≤ N := hT.trans hNT
  have hN1 : 1 < N := by omega
  let total (f : (ℕ × ℕ) → ℕ → ℝ) := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, f t q
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N
  let cut (t : ℕ × ℕ) (q : ℕ) := seedCutoff (Q t) (B t q)
  let P (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) :=
    primeWindow (B t q * N) (cut t q (227 / 50)) (cut t q (args j))
  let A (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (p : ℕ) :=
    singletonCommonBetaRemainder N (B t q * p) (Nat.ceil (cutoff N)) ((N : ℝ) ^ (beta ^ 2))
      (manuscriptWSeedSingletonFeedbackCutoff N t q j p)
      (Q t / ((B t q * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)
  let Mass (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (p : ℕ) := manuscriptWSeedSingletonFeedbackFibreMass N t q j p
  let th (t : ℕ × ℕ) (q : ℕ) := Theta N (Q t) {B t q} (fun _ => 1)
  have hargs (j : Fin 3) : 2 ≤ args j ∧ args j ≤ 227 / 50 ∧ 2 ≤ (227 / 50 : ℝ) * (1 - 1 / args j) := by
    fin_cases j <;> norm_num [args]
  have hrow (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t)
      (j : Fin 3) :
      (singletonBase (227 / 50) (args j) - epsilon / 3) * th t q +
        (∑ p ∈ P t q j, Mass t q j p) + (∑ p ∈ P t q j, A t q j p) ≤
      manuscriptWSeedSingletonFeedbackOuterCount N t q j := by
    let d := B t q
    let U := Q t / (d : ℝ)
    let z := cut t q (227 / 50)
    let u := cut t q (args j)
    let zAt := manuscriptWSeedSingletonFeedbackCutoff N t q j
    obtain ⟨hd, hU, hQN, hold, hzN, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
    have hU0 := zero_lt_one.trans hU
    have hzU : z ≤ U := Real.rpow_le_self_of_one_le hU.le (by norm_num)
    have hcut : (N : ℝ) ^ eta ≤ z :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) (by norm_num [eta, a])).trans hzN
    have hdN : d ≤ N := by
      exact_mod_cast ((one_lt_div (Nat.cast_pos.mpr hd)).mp hU).le.trans hQN
    have hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N := by
      rw [mul_comm]
      exact ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mp (hcut.trans hzU)).trans hQN
    have hθ (p : ℕ) : atomTheta N p (Q t / (p : ℝ)) = Theta N (Q t) {p} (fun _ => 1) := by
      simp only [atomTheta, Theta, Finset.sum_singleton, one_mul]
      ring
    have hθ0 : 0 ≤ th t q :=
      (Theta_pos hN (Q t) {d} (fun _ => 1) (fun _ h => (mem_singleton.mp h).symm ▸ hd)
        (fun _ _ => zero_le_one) (fun _ h => (mem_singleton.mp h).symm ▸ hU)
        ⟨d, mem_singleton_self _, zero_lt_one⟩).le
    let g := childArg U (227 / 50)
    let stat (p : ℕ) := (Real.log (g p - 1) - loss) * Theta N (Q t) {d * p} (fun _ => 1)
    let native (p : ℕ) := (sieveCount N (d * p) ((d * p) * N) (zAt p) : ℝ)
    have hstat : ∀ p ∈ P t q j, stat p + Mass t q j p + A t q j p ≤ native p := by
      intro p hp
      exact (hnative he E t ht q hq j p hp).2.2
    have hsum := sum_le_sum hstat
    simp only [sum_add_distrib] at hsum
    have hmain := mul_le_mul_of_nonneg_right (hmult N d hNT hd hdN U (227 / 50) (args j) loss
      hU (hargs j).1 (hargs j).2.1 (by norm_num) (hargs j).2.2 hcut hloss.le (min_le_left _ _)
      ((min_le_right _ _).trans_eq (by ring : epsilon / 36 = (epsilon / 6) / 6))) hθ0
    have hcollect :
        (∑ p ∈ P t q j, (Real.log (g p - 1) - loss) /
          (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U))) * th t q =
        ∑ p ∈ P t q j, stat p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpp, hpc, _, _⟩ := mem_primeWindow.mp hp
      have hp2 : 2 < p := by
        refine lt_of_le_of_ne hpp.two_le ?_
        intro hh
        exact (hpp.coprime_iff_not_dvd.mp (hpc.of_dvd_right (dvd_mul_left N d))) (hh ▸ even_iff_two_dvd.mp he)
      unfold stat
      rw [← hθ, atomTheta_insertion (by omega : 0 < N) hd hpp hp2 hpc hU, hθ]
      change _ = (Real.log (g p - 1) - loss) *
        (th t q / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U)))
      ring
    change _ ≤ (∑ p ∈ P t q j, (Real.log (g p - 1) - loss) /
      (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U))) * th t q at hmain
    rw [hcollect] at hmain
    have hsupport : ∀ p ∈ primeWindow 1 z u, (N : ℝ) ^ eta ≤ zAt p ∧ zAt p ≤ p := by
      intro p hp
      by_cases hs : p ∈ (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding
      · have hf := hnative he E t ht q hq j p (manuscriptWSeed_singleton_feedback_parents_subset hN1 ht hq j hs)
        exact ⟨hf.1, hf.2.1.trans (mem_primeWindow.mp hp).2.2.1⟩
      · simpa only [zAt, manuscriptWSeedSingletonFeedbackCutoff, if_neg hs] using
          And.intro hcut (mem_primeWindow.mp hp).2.2.1
    have htrim := native_singleton_le_clean_at_cutoffs hN he hd heta hcut zAt hsupport
    have hdFloor (p : ℕ) (hp : p ∈ d.primeFactors) : (N : ℝ) ^ eta ≤ (p : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) (by norm_num [eta, a])).trans (hold p hp)
    have hpaid := htrimPaid N d hNTtrim hd hdN (Q t) hQN hU hdFloor hsize
    rw [hθ] at hpaid
    change (2 / eta) * _ ≤ (epsilon / 6) * th t q at hpaid
    change (∑ p ∈ P t q j, native p) ≤ manuscriptWSeedSingletonFeedbackOuterCount N t q j + _ at htrim
    linarith only [htrim, hpaid, hsum, hmain]
  let Base := (∑ j, singletonBase (227 / 50) (args j)) - epsilon
  let TotalMass := total fun t q => ∑ j : Fin 3, ∑ p ∈ P t q j, Mass t q j p
  let TotalAP := total fun t q => ∑ j : Fin 3, ∑ p ∈ P t q j, A t q j p
  let Outer := total fun t q => ∑ j : Fin 3, manuscriptWSeedSingletonFeedbackOuterCount N t q j
  have hscalar : (∑ j : Fin 3, (singletonBase (227 / 50) (args j) - epsilon / 3)) = Base := by
    unfold Base
    rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hstat : Base * total th + TotalMass + TotalAP ≤ Outer := by
    unfold TotalMass TotalAP Outer total
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    rw [← hscalar, Finset.sum_mul]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => hrow t ht q hq j)
  have hAP : (total (manuscriptWSeedSingletonFeedbackLong N beta D)) - delta / 2 * singularNormalization N ≤
      TotalAP := by
    have h := (abs_le.mp (hshort E)).1
    change -(delta / 2 * singularNormalization N) ≤ TotalAP - _ at h
    linarith only [h]
  have hOuter : (total fun t q => ∑ j : Fin 3, manuscriptWSeedSingletonFeedbackRemainder N t q j) ≤
      -Outer + delta / 2 * singularNormalization N := by
    have h := hinner he E
    have heq : Outer = total (fun t q => ∑ j : Fin 3,
        let B := t.1 * t.2 * q
        let Q := manuscriptPrimeLevel N t
        let z := seedCutoff Q B (227 / 50)
        let u := seedCutoff Q B (args j)
        let A := manuscriptWSeedSingletonFeedbackParents N t q j
        (∑ r ∈ A, cleanCount N B (B * r.val) (seedCutoff Q (B * r.val) (16 / 5))) +
        ∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z) := by
      unfold Outer total
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro q hq
      exact Finset.sum_congr rfl (fun j _ => manuscriptWSeed_singleton_feedback_outer_count_eq hN1 ht hq j)
    rw [heq]
    exact h
  have hMass : TotalMass = total (fun t q => ∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
      Theta N (Q t) {B t q * r.1.val * r.2.val} (fun _ => 1)) := by
    unfold TotalMass total
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j _
    let F := manuscriptWSeedFeedbackSingles N t q j
    let S := manuscriptWSeedSingletonFeedbackParents N t q j
    let C (r : Fin (N + 1)) (s : ℕ) := Theta N (Q t) {B t q * r.val * s} (fun _ => 1)
    let M := Mass t q j
    have hs : S.map Fin.valEmbedding ⊆ P t q j := manuscriptWSeed_singleton_feedback_parents_subset hN1 ht hq j
    have hcut : (∑ p ∈ P t q j, M p) =
        ∑ r ∈ S, ∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r, C r s := by
      rw [← Finset.sum_sdiff hs]
      have hzero : (∑ p ∈ P t q j \ S.map Fin.valEmbedding, M p) = 0 := by
        apply sum_eq_zero
        intro p hp
        exact if_neg (mem_sdiff.mp hp).2
      rw [hzero, zero_add, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro r hr
      rw [manuscriptWSeed_singleton_feedback_seconds_eq hN1 ht hq j hr]
      have hr' : r.val ∈ S.map Fin.valEmbedding := mem_map.mpr ⟨r, hr, rfl⟩
      exact if_pos hr'
    refine hcut.trans ?_
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := S) (g := Prod.fst)
      (fun r hr => Finset.mem_image_of_mem Prod.fst hr) (fun r => C r.1 r.2.val)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro r _
    unfold manuscriptWSeedSingletonFeedbackSeconds
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    · intro p hp p' hp' heq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) (Fin.ext heq)
  change _ ≤ -(Base * total th) -
    (total fun t q => ∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
      Theta N (Q t) {B t q * r.1.val * r.2.val} (fun _ => 1)) -
    total (manuscriptWSeedSingletonFeedbackLong N beta D) +
    delta * singularNormalization N
  rw [← hMass]
  exact (hOuter.trans (by linarith only [hstat, hAP]))


end

end ImbalancedChen.P5U6CausalLevelGeometry
