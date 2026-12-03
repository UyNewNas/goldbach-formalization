import ImbalancedChen.P2EnhancedSingletonBaseIntegral
import ImbalancedChen.P2EnhancedTwentyOneManuscript

/-!
The original negative-singleton integral is the lower main term of the
actual clean prime counts. The remainder retains the same native Rosser
coefficients at the original total level and must be estimated one-sided.
-/

namespace ImbalancedChen.P2EnhancedNegativeSingletonBase

noncomputable section

open Finset Filter Wu2008DoubleSieve
open P2EnhancedSingletonNativeLower P2EnhancedSingletonBaseIntegral
open P2EnhancedLiteralSieveError P2EnhancedTwentyOneManuscript P2EnhancedTwentyOneTrimError
open P2EnhancedTwentyOneSameQWeighted P2EnhancedThetaReciprocalMass
open P2EnhancedCollisionThetaPayment
open MathlibNt.SieveTheory.SingularSeries
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open scoped Classical Topology

/-- The signed lower-sieve remainder for the actual inserted-prime window. -/
def singletonRemainder (N d cap : ℕ) (Q s0 t : ℝ) : ℝ :=
  ∑ p ∈ primeWindow (d * N) (cutoff Q d s0) (cutoff Q d t),
    nativeRemainder N (d * p) cap (cutoff Q d s0) (Q / ((d * p : ℕ) : ℝ))

private theorem appended_mask_iff {N d p n : ℕ} {z : ℝ} (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    Sifted ((d * p) * N) n z ↔ Sifted (d * N) n z := by
  have hmask : (d * N) ∣ (d * p) * N := by
    refine ⟨p, ?_⟩
    ring
  constructor
  · intro hs q hq hcop hqz
    apply hs q hq _ hqz
    apply hq.coprime_iff_not_dvd.mpr
    rw [show (d * p) * N = (d * N) * p by ring]
    intro hdiv
    rcases hq.dvd_mul.mp hdiv with hdiv | hdiv
    · exact (hq.coprime_iff_not_dvd.mp hcop) hdiv
    · rcases (Nat.dvd_prime hp).mp hdiv with h | h
      · exact hq.ne_one h
      · exact (not_lt_of_ge hz) (h ▸ hqz)
  · exact fun hs q hq hcop => hs q hq (hcop.of_dvd_right hmask)

theorem native_singleton_le_clean_at_cutoffs {N d : ℕ} {eta z y : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ z) (zAt : ℕ → ℝ)
    (hcutAt : ∀ p ∈ primeWindow 1 z y, (N : ℝ) ^ eta ≤ zAt p ∧ zAt p ≤ p) :
    (∑ p ∈ primeWindow (d * N) z y, (sieveCount N (d * p) ((d * p) * N) (zAt p) : ℝ)) ≤
      (∑ p ∈ primeWindow 1 z y, cleanCount N d (d * p) (zAt p)) +
        (2 / eta) * (trimExceptions N d ∅ ((N : ℝ) ^ eta)).card := by
  let X := primeWindow 1 z y
  let T := trimExceptions N d ∅ ((N : ℝ) ^ eta)
  have ht (p : ℕ) (hp : p ∈ X) : p.Prime ∧ (N : ℝ) ^ eta ≤ (p : ℝ) := by
    obtain ⟨h, _, hl, _⟩ := mem_primeWindow.mp hp
    exact ⟨h, hcut.trans hl⟩
  have hfilter : X.filter (fun p => p.Coprime N) = primeWindow N z y := by
    ext p
    simp only [X, mem_filter, mem_primeWindow]
    have h := Nat.coprime_one_right p
    tauto
  have hdiff := masked_tuple_sum_difference (r := 1) (d := d) X (fun p _ => p) id
    zAt hN he hd heta (fun _ _ _ _ h => congrFun h 0)
    (fun p hp _ => ⟨(ht p hp).1, dvd_refl p, (ht p hp).2⟩)
  simp only [Fin.forall_fin_one, id_eq, pow_one] at hdiff
  rw [← sum_filter, hfilter] at hdiff
  have htrim := literal_sum_le_clean_sum_add (r := 1) (d := d) ∅ X X
    (fun p _ => p) id zAt hN he hd heta
    (fun _ _ _ _ h => congrFun h 0) (fun p hp => (hcutAt p hp).1)
    (fun p hp => sifted_prime_of_le (ht p hp).1 (ht p hp).2)
    (fun p hp _ => ⟨(ht p hp).1, dvd_refl p, (ht p hp).2⟩) (fun _ hp _ => hp)
  simp only [id_eq, pow_one] at htrim
  have hcar (p : ℕ) (hp : p ∈ primeWindow (d * N) z y) :
      sieveCarrier N (d * p) ((d * p) * N) (zAt p) = sieveCarrier N (d * p) (d * N) (zAt p) := by
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeWindow.mp hp
    have hp' : p ∈ X := mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right _, hlo, hhi⟩
    ext ell
    simp only [sieveCarrier, mem_filter, appended_mask_iff hpp (hcutAt p hp').2]
  have hsubset : primeWindow (d * N) z y ⊆ primeWindow N z y := by
    intro p hp
    obtain ⟨hpp, hc, hzp, hpy⟩ := mem_primeWindow.mp hp
    exact mem_primeWindow.mpr ⟨hpp, hc.of_dvd_right (dvd_mul_left N d), hzp, hpy⟩
  have hsum (p : ℕ) (hp : p ∈ primeWindow (d * N) z y) :
      (sieveCount N (d * p) ((d * p) * N) (zAt p) : ℝ) =
        ((sieveCarrier N (d * p) (d * N) (zAt p)).card : ℝ) := by
    simp only [sieveCount, Int.cast_natCast, hcar p hp]
  have hOld : ((exceptionalOutputs N d).card : ℝ) ≤ T.card := by
    dsimp only [T]
    exact_mod_cast (card_le_card (subset_union_left : exceptionalOutputs N d ⊆
      trimExceptions N d ∅ ((N : ℝ) ^ eta)))
  calc
    _ = ∑ p ∈ primeWindow (d * N) z y, ((sieveCarrier N (d * p) (d * N) (zAt p)).card : ℝ) :=
      sum_congr rfl hsum
    _ ≤ ∑ p ∈ primeWindow N z y, ((sieveCarrier N (d * p) (d * N) (zAt p)).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (∑ p ∈ X, literalCount N (d * p) (zAt p)) + (1 / eta) * (exceptionalOutputs N d).card := by
      linarith only [(abs_le.mp hdiff).2]
    _ ≤ (∑ p ∈ X, cleanCount N d (d * p) (zAt p)) + (1 / eta) * T.card + (1 / eta) * T.card :=
      add_le_add htrim (mul_le_mul_of_nonneg_left hOld (by positivity))
    _ = _ := by dsimp only [X, T]; ring

theorem native_singleton_le_manuscript {N d : ℕ} {eta z y : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ z) :
    (∑ p ∈ primeWindow (d * N) z y, (sieveCount N (d * p) ((d * p) * N) z : ℝ)) ≤
      manuscriptSingle N d z y +
        (2 / eta) * (trimExceptions N d ∅ ((N : ℝ) ^ eta)).card := by
  have h := native_singleton_le_clean_at_cutoffs hN he hd heta hcut (y := y) (fun _ => z)
    (fun p hp => ⟨hcut, (mem_primeWindow.mp hp).2.2.1⟩)
  exact h

theorem atomTheta_insertion {N d p : ℕ} {Q : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hp : p.Prime) (hp2 : 2 < p) (hc : p.Coprime (d * N)) (hR : 1 < Q / (d : ℝ)) :
    atomTheta N (d * p) (Q / ((d * p : ℕ) : ℝ)) =
      atomTheta N d (Q / (d : ℝ)) /
        (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log (Q / (d : ℝ)))) := by
  have h := wu_inserted_theta_weight hN hd hp hp2 (hc.of_dvd_right (dvd_mul_left N d)) hR
  have hpd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (hc.of_dvd_right (dvd_mul_right d N))
  rw [if_neg hpd, div_div] at h
  unfold atomTheta
  simp only [Nat.cast_mul]
  convert congrArg (fun x : ℝ => 4 * logarithmicIntegral N * x) h using 1 <;> ring

/-- The removal of the old mask and the squarefree correction fit in
the parent Theta allowance at either admitted singleton cutoff. -/
theorem exists_singleton_trim_theta_budget {eta epsilon : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d : ℕ, T ≤ N → 0 < d → d ≤ N → ∀ Q : ℝ,
      Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) →
      (∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ)) →
      (d : ℝ) * (N : ℝ) ^ eta ≤ N →
      (2 / eta) * ((trimExceptions N d ∅ ((N : ℝ) ^ eta)).card : ℝ) ≤
        epsilon * atomTheta N d (Q / (d : ℝ)) := by
  have hU := liuUniversalProduct_pos
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C := (2 / eta) * (1 / eta + 2 + 1 / Real.log 2)
  obtain ⟨T3, hT3, hpay⟩ := power_log_error_budget 1 (C := C) (α := eta)
    (ε := 2 * liuUniversalProduct * epsilon) (by dsimp [C]; positivity) heta (by positivity)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T4, hLog⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨T5, hPow⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (c := 4) (by norm_num) heta)
  refine ⟨max 4 (max T3 (max T4 T5)), by omega, ?_⟩
  intro N d hNT hd hdN Q hQN hR hold hsize
  have hN : 4 ≤ N := by omega
  let R := Q / (d : ℝ)
  let L := Real.log (N : ℝ)
  have hlog : 1 ≤ L := hLog N (by omega)
  have hz4 : 4 ≤ (N : ℝ) ^ eta := by simpa only [pow_zero, mul_one] using hPow N (by omega)
  have hRN : R ≤ N := residual_level_le_N hd hQN
  have hE := trimExceptions_card_le (∅ : Finset ℝ) (show 1 < N by omega) hd hdN heta
    hold hsize ((by norm_num : (2 : ℝ) ≤ 4).trans hz4)
  simp only [card_empty, Nat.cast_zero, add_zero] at hE
  let V := (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta)
  have hErr : (2 / eta) * ((trimExceptions N d ∅ ((N : ℝ) ^ eta)).card : ℝ) ≤
      C * (N : ℝ) * L / (N : ℝ) ^ eta * (1 / (d : ℝ)) := by
    have hc1 := le_mul_of_one_le_right (show 0 ≤ (1 / eta + 2 : ℝ) by positivity) hlog
    have hc : 1 / eta + L / Real.log 2 + 2 ≤ (1 / eta + 2 + 1 / Real.log 2) * L := by
      calc
        _ = (1 / eta + 2) + L / Real.log 2 := by ring
        _ ≤ (1 / eta + 2) * L + L / Real.log 2 := add_le_add hc1 le_rfl
        _ = _ := by ring
    calc
      _ ≤ (2 / eta) * ((1 / eta + L / Real.log 2 + 2) * V) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [V, L, mul_div_assoc] using hE
      _ ≤ (2 / eta) * (((1 / eta + 2 + 1 / Real.log 2) * L) * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by dsimp [V]; positivity)) (by positivity)
      _ = _ := by dsimp only [C, V]; ring
  have htheta := Theta_lower hN Q {d} (fun _ => (1 : ℝ))
      (fun a ha => (mem_singleton.mp ha).symm ▸ hd)
      (fun _ _ => zero_le_one)
      (fun a ha => (mem_singleton.mp ha).symm ▸ ⟨hR, hRN⟩)
  simp only [Theta, sum_singleton, one_mul] at htheta
  have hPaid := mul_le_mul_of_nonneg_right (hpay N (by omega : T3 ≤ N))
    (by positivity : 0 ≤ (1 / (d : ℝ)))
  rw [pow_one] at hPaid
  have herr : (2 / eta) * ((trimExceptions N d ∅ ((N : ℝ) ^ eta)).card : ℝ) ≤
      epsilon * atomTheta N d R := by
    apply hErr.trans (hPaid.trans _)
    convert mul_le_mul_of_nonneg_left htheta (heps.le) using 1 <;>
      (try dsimp only [atomTheta, R, L]) <;> ring
  exact herr

private theorem fourthRowMotherSingle_eq_sieve_window (N d : ℕ) (z y : ℝ) :
    fourthRowMotherSingle N d (d * N) z y =
      ∑ p ∈ primeWindow (d * N) z y, (sieveCount N (d * p) ((d * p) * N) z : ℝ) := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hprime, _, hlow, _⟩ := mem_primeWindow.mp hp
  have hcarrier : sourceSieveCarrier N (d * p) (d * N) z =
      sieveCarrier N (d * p) ((d * p) * N) z := by
    rw [sourceSieveCarrier_eq_ite]
    have hd' : Sifted (d * N) d z := fun q hq hcop _ hd =>
      (hq.coprime_iff_not_dvd.mp hcop) (dvd_mul_of_dvd_left hd N)
    have hp' : Sifted (d * N) p z := sifted_prime_of_le hprime hlow
    rw [if_pos (sifted_mul_iff _ _ _ _ |>.mpr ⟨hd', hp'⟩)]
    ext ell
    simp only [sieveCarrier, Finset.mem_filter, appended_mask_iff hprime hlow]
  rw [sourceSieveCount, sieveCount, hcarrier]

/-- The native window on the original upper-bound side, with the cutoff
retained when the appended prime is included in the target mask. -/
theorem negative_singleton_native_window_lower {eta epsilon δ : ℝ}
    (heta : 0 < eta) (heps : 0 < epsilon) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδeps : δ ≤ epsilon / 6)
    (T1 : ℕ) (childError : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hnative : ∀ N d cap : ℕ, T1 ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - δ) * atomTheta N d R + childError N d cap z R ≤
        (sieveCount N d (d * N) z : ℝ)) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d →
      ∀ Q s0 t : ℝ, Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ eta ≤ cutoff Q d s0 → cutoff Q d s0 ≤ cap →
      (singletonBase s0 t - epsilon) * atomTheta N d (Q / (d : ℝ)) +
        (∑ p ∈ primeWindow (d * N) (cutoff Q d s0) (cutoff Q d t),
          childError N (d * p) cap (cutoff Q d s0) (Q / ((d * p : ℕ) : ℝ))) ≤
          fourthRowMotherSingle N d (d * N) (cutoff Q d s0) (cutoff Q d t) := by
  obtain ⟨T2, hT2, hmult⟩ := singleton_prime_multiplier heta heps
  obtain ⟨T5, hPow⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (c := 4) (by norm_num) heta)
  refine ⟨max T1 (max T2 T5), by omega, ?_⟩
  intro N d cap hNT he hd Q s0 t hQN hR ht ht0 hs05 hgate hcut hcap
  have hN : 4 ≤ N := by omega
  let R := Q / (d : ℝ)
  let z := cutoff Q d s0
  let y := cutoff Q d t
  let P := primeWindow (d * N) z y
  have hz4 : 4 ≤ (N : ℝ) ^ eta := by simpa only [pow_zero, mul_one] using hPow N (by omega)
  have hRN : R ≤ N := residual_level_le_N hd hQN
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdN : d ≤ N := by
    have h := ((lt_div_iff₀ hdpos).mp hR).le
    rw [one_mul] at h
    exact_mod_cast h.trans hQN
  have hs0 : 0 < s0 := by linarith
  have htpos : 0 < t := by linarith
  have hRpos : 0 < R := lt_trans zero_lt_one hR
  have hyR : y ≤ R := Real.rpow_le_self_of_one_le hR.le
    ((div_le_iff₀ htpos).mpr (by linarith))
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : 0 ≤ (N : ℝ) / (2 * Real.log N)).trans (box_trueLi_lower hN)
  have hΘ : 0 ≤ atomTheta N d R := by
    have hc := wuSingularSeries_pos (d*N) (Nat.mul_pos hd (by omega))
    have hl := Real.log_pos hR
    unfold atomTheta
    positivity
  have hstat (p : ℕ) (hp : p ∈ P) :
      (Real.log (childArg R s0 p - 1) - δ) *
        (atomTheta N d R /
          (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R))) +
        childError N (d * p) cap z (Q / ((d * p : ℕ) : ℝ)) ≤
      (sieveCount N (d * p) ((d * p) * N) z : ℝ) := by
    obtain ⟨hpp, hcop, hz, hy⟩ := mem_primeWindow.mp hp
    have hp2r : (2 : ℝ) < p := (by norm_num : (2 : ℝ) < 4).trans_le (hz4.trans (hcut.trans hz))
    have hp2 : 2 < p := by exact_mod_cast hp2r
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hchild : Q / ((d * p : ℕ) : ℝ) = R / (p : ℝ) := by
      rw [Nat.cast_mul]
      dsimp only [R]
      ring
    have hchild1 : 1 < Q / ((d * p : ℕ) : ℝ) := by
      rw [hchild]
      exact (one_lt_div hp0).mpr (hy.trans_le hyR)
    have hchildN : Q / ((d * p : ℕ) : ℝ) ≤ N := by
      rw [hchild]
      exact (div_le_self hRpos.le hp1).trans hRN
    have hdchild : d * p ≤ N := by
      have h : ((d * p : ℕ) : ℝ) < Q :=
        (one_lt_div (by positivity)).mp hchild1
      exact_mod_cast h.le.trans hQN
    have harg : childArg R s0 p = Real.log (Q / ((d * p : ℕ) : ℝ)) / Real.log z := by
      rw [hchild, reboxing_log_denominator hR hp0, childArg]
      change _ = _ / Real.log (R ^ (1 / s0))
      rw [Real.log_rpow hRpos]
      field_simp [hs0.ne', (Real.log_pos hR).ne']
      dsimp only [R]
      field_simp [(Real.log_pos hR).ne']
    obtain ⟨h2, h4⟩ := child_arg_bounds hR ht ht0 hs05 hgate
      (mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right _, hz, hy⟩)
    rw [← atomTheta_insertion (by omega) hd hpp hp2 hcop hR]
    exact hnative N (d*p) cap (by omega) he (Nat.mul_pos hd hpp.pos) hdchild
      z _ _ hcut hcap hchild1 hchildN harg h2 h4
  have hmult' := hmult N d (by omega) hd hdN R s0 t δ hR ht ht0 hs05 hgate
    hcut hδ.le hδ1 hδeps
  have hmain := mul_le_mul_of_nonneg_right hmult' hΘ
  have hsum := sum_le_sum (fun p hp => hstat p hp)
  rw [sum_add_distrib] at hsum
  have hcollect :
      (∑ p ∈ P, (Real.log (childArg R s0 p - 1) - δ) /
        (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R))) * atomTheta N d R =
      ∑ p ∈ P, (Real.log (childArg R s0 p - 1) - δ) *
        (atomTheta N d R / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R))) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    ring
  change (singletonBase s0 t - epsilon) * atomTheta N d R ≤
    (∑ p ∈ P, (Real.log (childArg R s0 p - 1) - δ) /
      (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log R))) * atomTheta N d R at hmain
  rw [hcollect] at hmain
  rw [← fourthRowMotherSingle_eq_sieve_window] at hsum
  linarith only [hmain, hsum]

/-- The original singleton window uses a child bound at the same
native level. The child error is carried through the exact window sum. -/
theorem negative_singleton_base_of_child_lower {eta epsilon δ : ℝ}
    (heta : 0 < eta) (heps : 0 < epsilon) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδeps : δ ≤ epsilon / 12)
    (T1 : ℕ) (childError : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hnative : ∀ N d cap : ℕ, T1 ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - δ) * atomTheta N d R + childError N d cap z R ≤
        (sieveCount N d (d * N) z : ℝ)) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d →
      ∀ Q s0 t : ℝ, Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ eta ≤ cutoff Q d s0 → cutoff Q d s0 ≤ cap →
      (∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ)) →
      (singletonBase s0 t - epsilon) * atomTheta N d (Q / (d : ℝ)) +
        (∑ p ∈ primeWindow (d * N) (cutoff Q d s0) (cutoff Q d t),
          childError N (d * p) cap (cutoff Q d s0) (Q / ((d * p : ℕ) : ℝ))) ≤
          manuscriptSingle N d (cutoff Q d s0) (cutoff Q d t) := by
  obtain ⟨T1', hT1', hnative'⟩ := negative_singleton_native_window_lower heta (half_pos heps)
    hδ hδ1 (by linarith only [hδeps]) T1 childError hnative
  obtain ⟨Ttrim, _, htrimPaid⟩ := exists_singleton_trim_theta_budget heta (half_pos heps)
  refine ⟨max T1' Ttrim, hT1'.trans (le_max_left _ _), ?_⟩
  intro N d cap hN he hd Q s0 t hQN hR ht ht0 hs05 hgate hcut hcap hold
  have hN4 : 4 ≤ N := hT1'.trans ((le_max_left _ _).trans hN)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdN : d ≤ N := by
    have h := ((lt_div_iff₀ hdpos).mp hR).le
    rw [one_mul] at h
    exact_mod_cast h.trans hQN
  have hzR : cutoff Q d s0 ≤ Q / (d : ℝ) := Real.rpow_le_self_of_one_le hR.le
    ((div_le_iff₀ (by linarith : 0 < s0)).mpr (by linarith))
  have hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N := by
    rw [mul_comm]
    exact ((le_div_iff₀ hdpos).mp (hcut.trans hzR)).trans hQN
  have hbound := hnative' N d cap ((le_max_left _ _).trans hN) he hd Q s0 t hQN hR ht ht0 hs05 hgate hcut hcap
  have herr := htrimPaid N d ((le_max_right _ _).trans hN) hd hdN Q hQN hR hold hsize
  have htrim := native_singleton_le_manuscript hN4 he hd heta hcut (y := cutoff Q d t)
  rw [← fourthRowMotherSingle_eq_sieve_window] at htrim
  linarith only [hbound, htrim, herr]

/-- The original negative singleton estimate with the native signed AP
remainder retained. The threshold works for all three upper limits and
all marked divisors at the same total level. -/
theorem negative_singleton_base_with_signed_remainder {eta epsilon : ℝ}
    (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d →
      ∀ Q s0 t : ℝ, Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ eta ≤ cutoff Q d s0 → cutoff Q d s0 ≤ cap →
      (∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ)) →
      (singletonBase s0 t - epsilon) * atomTheta N d (Q / (d : ℝ)) +
        singletonRemainder N d cap Q s0 t ≤
          manuscriptSingle N d (cutoff Q d s0) (cutoff Q d t) := by
  let δ := min 1 (epsilon / 12)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨T, _, h⟩ := native_log_lower heta hδ
  exact negative_singleton_base_of_child_lower heta heps hδ (min_le_left _ _) (min_le_right _ _)
    T nativeRemainder h

/-- The original three-window aggregation for a child remainder whose
one-window bounds all use the same normalization. -/
theorem three_negative_singletons_of_window_lower {ι : Type*} {eta epsilon : ℝ}
    (T : ℕ) (hT : 4 ≤ T)
    (windowError : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d →
      ∀ Q s0 t : ℝ, Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ eta ≤ cutoff Q d s0 → cutoff Q d s0 ≤ cap →
      (∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ)) →
      (singletonBase s0 t - epsilon / 3) * atomTheta N d (Q / (d : ℝ)) +
        windowError N d cap Q s0 t ≤ manuscriptSingle N d (cutoff Q d s0) (cutoff Q d t)) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N cap : ℕ, T ≤ N → Even N →
      ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ),
      Q ≤ (N : ℝ) → s0 ≤ 5 →
      (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
      (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
        (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
        (∑ j ∈ E, weight j * ∑ i : Fin 3, windowError N (B j) cap Q s0 (t i)) ≤
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  refine ⟨T, hT, ?_⟩
  intro N cap hNT he Q s0 t E B weight hQN hs05 ht hB hcut hold
  let K := (∑ i : Fin 3, singletonBase s0 (t i)) - epsilon
  let θ := fun j => atomTheta N (B j) (Q / (B j : ℝ))
  let Err := fun j => ∑ i : Fin 3, windowError N (B j) cap Q s0 (t i)
  let Count := fun j => ∑ i : Fin 3,
    manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i))
  have hlocal (j : ι) (hj : j ∈ E) : K * θ j + Err j ≤ Count j := by
    have hs := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ =>
      h N (B j) cap hNT he (hB j hj).1 Q s0 (t i) hQN (hB j hj).2.2
        (ht i).1 (ht i).2.1 hs05 (ht i).2.2 (hcut j hj).1 (hcut j hj).2 (hold j hj))
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib] at hs
    have heq : (∑ _i : Fin 3, epsilon / 3) = epsilon := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [heq] at hs
    exact hs
  have htotal := sum_le_sum (s := E) (fun j hj => mul_le_mul_of_nonneg_left (hlocal j hj)
    (hB j hj).2.1)
  simp only [mul_add, sum_add_distrib] at htotal
  have hmean : (∑ j ∈ E, weight j * (K * θ j)) =
      K * (4 * logarithmicIntegral N * ∑ j ∈ E,
        weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) := by
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [θ, atomTheta]
    ring
  rw [hmean] at htotal
  exact htotal

/-- The three negative windows have one threshold and one common parent
normalization. The result keeps the signed remainder for each window. -/
theorem three_negative_singletons_with_signed_remainder {ι : Type*} {eta epsilon : ℝ}
    (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N cap : ℕ, T ≤ N → Even N →
      ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ),
      Q ≤ (N : ℝ) → s0 ≤ 5 →
      (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
      (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
        (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
        (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) ≤
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  obtain ⟨T, hT, h⟩ := negative_singleton_base_with_signed_remainder heta
    (show 0 < epsilon / 3 by positivity)
  exact three_negative_singletons_of_window_lower T hT singletonRemainder h

end
end ImbalancedChen.P2EnhancedNegativeSingletonBase
