import ImbalancedChen.P5U6ManuscriptBuchstabDensity
import ImbalancedChen.P2EnhancedCollisionThetaPayment
import ImbalancedChen.P2EnhancedSeedSameQFeedbackGeometry
import MathlibNt.Wu2008DoubleSieve.PhiBuchstab

/-! The revised sixth-row seed uses the original finite marked counts.
The frozen Buchstab window leads to the same-Q twenty-one-term inequality
at each actual seed prefix, with every arithmetic correction retained. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open scoped Classical BigOperators
open Wu2008DoubleSieve Filter
open P5CausalPrimeCorrectionPayment (cutoff)
open P5SelectedMaskTransport (sixthSupport sixthWeight)
open P2EnhancedLowerPrimeChildCarriers (residualLevel buchstabArgument parentProduct)
open P2EnhancedLowerPrimeChildCarriers
  (physicalPrime relativePrime singleWord singleChildren mem_singleChildren
    pairWord pairPoint pairChildren mem_pairChildren)
open P2EnhancedLowerPrimeChildGeometry (single_actual_residual pair_actual_residual relativePrime_physical)
open P2EnhancedSeedSameQFeedbackGeometry (all_four_pair_sameQ all_three_singleton_nested_sameQ)
open P2EnhancedSeedSingletonPrimitive (parameters)

private theorem manuscriptWSeed_feedback_level {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let x := currentChenUpsilon6LogCoordinates N t
    let chi := physicalPrime N q
    let T := x 1 + x 0 + chi
    let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N (manuscriptPrimeLevel N t)
      [t.2, t.1, q]
    physicalLevel (x 0) (x 1) = T + L ∧
      0 < L ∧ L / (11 / 5) < chi ∧ 2 ≤ (1 - T) / L := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨hs, hseed⟩ := Finset.mem_filter.mp hj
  let x := currentChenUpsilon6LogCoordinates N t
  let Q := manuscriptPrimeLevel N t
  let chi := physicalPrime N j.val
  let v := buchstabArgument Q [t.2, t.1] j.val
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q [t.2, t.1, j.val]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hNr
  have hlogq : 0 < Real.log (j.val : ℝ) := Real.log_pos
    (by exact_mod_cast (P2EnhancedLowerPrimeChildCarriers.mem_singleChildren.mp hs).1.1.one_lt)
  have hchip : 0 < chi := div_pos hlogq hlogN
  have hroot :
      P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q [t.2, t.1] = residual x := by
    unfold P2EnhancedLowerPrimeChildGeometry.physicalLevel Q x
    rw [manuscriptPrimeResidualLevel hN ht, Real.log_rpow (zero_lt_one.trans hNr)]
    exact mul_div_cancel_right₀ _ hlogN.ne'
  have hLsub : L = residual x - chi := by
    rw [← hroot]
    exact (single_actual_residual hs).2.2
  have hpos : 0 < L := div_pos (Real.log_pos (single_actual_residual hs).1) hlogN
  have hv : v = (residual x - chi) / chi := by
    unfold v buchstabArgument Q chi physicalPrime
    rw [manuscriptPrimeResidualLevel hN ht, Real.log_rpow (zero_lt_one.trans hNr)]
    change (residual x * Real.log (N : ℝ) - Real.log (j.val : ℝ)) / Real.log (j.val : ℝ) = _
    field_simp [hlogN.ne', hlogq.ne']
  have hLv : L = v * chi := by rw [hv, div_mul_cancel₀ _ hchip.ne', hLsub]
  have hstrict : v < 11 / 5 := manuscriptSeedChild_argument_lt hN ht hs hseed
  have hcap := P5CausalPrimeCorrectionPayment.original_U6_level_le_cap x
  have ⟨hx0, _, hx1, _⟩ :=
    mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
  norm_num [a, h] at hx0 hx1
  have hlevel : physicalLevel (x 0) (x 1) = x 1 + x 0 + chi + L := by
    rw [hLsub]
    unfold residual
    ring
  refine ⟨hlevel, hpos, ?_, ?_⟩
  · change L / (11 / 5) < chi
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 11 / 5)).mpr
    rw [hLv, mul_comm chi]
    exact mul_lt_mul_of_pos_right hstrict hchip
  · change 2 ≤ (1 - (x 1 + x 0 + chi)) / L
    change (417 / 5000 : ℝ) ≤ x 0 at hx0
    change (19 / 125 : ℝ) ≤ x 1 at hx1
    apply (le_div_iff₀ hpos).mpr
    linarith only [hlevel, hcap, hx0, hx1, hchip.le]

/-- An actual supported pair of the original second-seed W2 rule uses the
same total level after both primes are appended. The full squares and the
squares after removing the original selected prime hold at their respective
levels. -/
theorem manuscriptWSeed_pair_sameQ {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 4) {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ pairChildren 0 piece N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q))
    (hshort : P5OriginalFeedbackDomains.pairProfile parameters piece
      (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5) :
    let x := currentChenUpsilon6LogCoordinates N t
    let nu := physicalLevel (x 0) (x 1)
    let T := x 1 + x 0 + physicalPrime N q
    let u := physicalPrime N r.1.val
    let v := physicalPrime N r.2.val
    let R := P2EnhancedLowerPrimeChildGeometry.physicalLevel N (manuscriptPrimeLevel N t)
      (pairWord [t.2, t.1, q] r.1.val r.2.val)
    nu = T + v + u + R ∧ 0 < R ∧ R / (11 / 5) ≤ u ∧
      u < v ∧ v < physicalPrime N q ∧ T + 2 * v < nu ∧ T + v + 2 * u < nu ∧
      (T - x 1) + 2 * v < nu - x 1 ∧ (T - x 1) + v + 2 * u < nu - x 1 ∧
      2 ≤ (1 - (T + v + u)) / R := by
  let x := currentChenUpsilon6LogCoordinates N t
  let nu := physicalLevel (x 0) (x 1)
  let T := x 1 + x 0 + physicalPrime N q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := pairPoint Q old r.1.val r.2.val
  obtain ⟨hlevel, hL, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  change nu = T + L at hlevel
  have hbank : P5OriginalActionMassBound.originalW2At 0 = parameters := rfl
  have hm := mem_pairChildren.mp hr
  have hdomain := hm.2.2.2.1
  rw [hbank] at hdomain
  have hz : z ∈ P2EnhancedSeedActualFeedbackAssembly.supportedPair piece := ⟨hdomain, hshort⟩
  obtain ⟨hT, hR, hcut, huv, hvS, hSchi, hsq, hsq', _, _⟩ :=
    all_four_pair_sameQ hlevel hL hchi halpha piece hz
  have hsmall : L * z 0 = physicalPrime N r.1.val := relativePrime_physical hm.2.1
  have hlarge : L * z 1 = physicalPrime N r.2.val := relativePrime_physical hm.2.1
  have hremain : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q
      (pairWord old r.1.val r.2.val) = L * (1 - z 0 - z 1) := by
    rw [(pair_actual_residual hr).2.2, ← hsmall, ← hlarge]
    ring
  have hpos : 0 < L * z 0 := by
    rw [hsmall]
    exact div_pos (Real.log_pos (by exact_mod_cast hm.1.1.1.one_lt))
      (Real.log_pos (by exact_mod_cast hN))
  have hbefore : 2 * L ≤ 1 - T := (le_div_iff₀ hL).mp halpha
  change nu = T + physicalPrime N r.2.val + physicalPrime N r.1.val +
      P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (pairWord old r.1.val r.2.val) ∧ _
  rw [← hsmall, ← hlarge, hremain]
  refine ⟨hT, hR, hcut, huv, hvS.trans hSchi, hsq, hsq',
    by linarith only [hsq], by linarith only [hsq'], ?_⟩
  apply (le_div_iff₀ hR).mpr
  linarith only [hT, hlevel, hbefore, hpos, huv]

/-- The three original W2 singleton pieces and their nested Buchstab
children keep the literal prime word and its total level. The two
new squares also hold after subtracting the original selected exponent. -/
theorem manuscriptWSeed_singleton_nested_sameQ {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) {r s : Fin (N + 1)}
    (hr : r ∈ singleChildren (.w2 0 piece) N (manuscriptPrimeLevel N t) [t.2, t.1, q]
      (physicalPrime N q))
    (hs : s ∈ singleChildren (.buchstab false (P2EnhancedSeedSingletonPrimitive.profile
      (relativePrime (manuscriptPrimeLevel N t) [t.2, t.1, q] r.val)))
      N (manuscriptPrimeLevel N t) (singleWord [t.2, t.1, q] r.val) (physicalPrime N r.val))
    (hshort : buchstabArgument (manuscriptPrimeLevel N t) (singleWord [t.2, t.1, q] r.val)
      s.val ≤ 11 / 5) :
    let x := currentChenUpsilon6LogCoordinates N t
    let nu := physicalLevel (x 0) (x 1)
    let T := x 1 + x 0 + physicalPrime N q
    let u := physicalPrime N r.val
    let v := physicalPrime N s.val
    let R := P2EnhancedLowerPrimeChildGeometry.physicalLevel N (manuscriptPrimeLevel N t)
      (singleWord (singleWord [t.2, t.1, q] r.val) s.val)
    nu = T + u + v + R ∧ 0 < R ∧ R / (11 / 5) ≤ v ∧
      v < u ∧ u < physicalPrime N q ∧ T + 2 * u < nu ∧ T + u + 2 * v < nu ∧
      (T - x 1) + 2 * u < nu - x 1 ∧ (T - x 1) + u + 2 * v < nu - x 1 ∧
      2 ≤ (1 - (T + u + v)) / R := by
  let x := currentChenUpsilon6LogCoordinates N t
  let nu := physicalLevel (x 0) (x 1)
  let T := x 1 + x 0 + physicalPrime N q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let parent := singleWord old r.val
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := relativePrime Q old r.val
  let w := buchstabArgument Q parent s.val
  obtain ⟨hlevel, hL, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  change nu = T + L at hlevel
  have hbank : P5OriginalActionMassBound.originalW2At 0 = parameters := rfl
  have hm := mem_singleChildren.mp hr
  have hdomain := hm.2.2.1
  change z ∈ P5OriginalActionMassBound.W2SingletonDomain
    (P5OriginalActionMassBound.originalW2At 0) piece at hdomain
  rw [hbank] at hdomain
  have hw : w ∈ Set.Icc (P2EnhancedSeedSingletonPrimitive.profile z - 1) (11 / 5) :=
    ⟨(mem_singleChildren.mp hs).2.2.1.2.1, hshort⟩
  have hz := hdomain
  rw [P2EnhancedSeedSingletonPrimitive.original_singleton_domain] at hz
  have hprofile := P2EnhancedSeedSingletonPrimitive.profile_gt_two
    (hz.2.le.trans (P2EnhancedSeedSingletonPrimitive.literal_bounds piece).2.2.2.1)
  have hwgt : 1 < w := by linarith only [hw.1, hprofile]
  obtain ⟨hT, hw1, hR, hcut, hlower, horder, hhi, hceiling, hsq, _, _, _⟩ :=
    all_three_singleton_nested_sameQ hlevel hL hchi halpha piece hdomain hw
  have hu : L * z = physicalPrime N r.val := relativePrime_physical hm.2.1
  have hparent : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q parent = L * (1 - z) := by
    rw [(single_actual_residual hr).2.2, ← hu]
    ring
  have hlog : 0 < Real.log (s.val : ℝ) := Real.log_pos
    (by exact_mod_cast (mem_singleChildren.mp hs).1.1.one_lt)
  have hwLog : w * Real.log (s.val : ℝ) =
      Real.log (residualLevel Q parent) - Real.log (s.val : ℝ) :=
    div_mul_cancel₀ _ hlog.ne'
  have hv : (L * (1 - z)) / (w + 1) = physicalPrime N s.val := by
    rw [← hparent]
    apply (div_eq_iff (by linarith only [hw1] : w + 1 ≠ 0)).mpr
    unfold P2EnhancedLowerPrimeChildGeometry.physicalLevel physicalPrime
    rw [div_mul_eq_mul_div]
    congr 1
    nlinarith only [hwLog]
  have hremain : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) =
      (L * (1 - z)) * w / (w + 1) := by
    rw [(single_actual_residual hs).2.2, hparent, ← hv]
    field_simp [show w + 1 ≠ 0 by linarith only [hw1]]
    ring
  have hrpos : 0 < physicalPrime N r.val :=
    div_pos (Real.log_pos (by exact_mod_cast hm.1.1.one_lt))
      (Real.log_pos (by exact_mod_cast hN))
  have hspos : 0 < physicalPrime N s.val :=
    div_pos hlog (Real.log_pos (by exact_mod_cast hN))
  rw [← hu] at hrpos
  rw [← hv] at hspos
  have hRgt : L * (1 - z) / (w + 1) < (L * (1 - z)) * w / (w + 1) := by
    rw [show (L * (1 - z)) * w / (w + 1) = (L * (1 - z) / (w + 1)) * w by ring]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hwgt hspos
  have hsq' : T + L * z + 2 * (L * (1 - z) / (w + 1)) < nu := by
    linarith only [hT, hRgt]
  have hbefore : 2 * L ≤ 1 - T := (le_div_iff₀ hL).mp halpha
  change nu = T + physicalPrime N r.val + physicalPrime N s.val +
        P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) ∧ _
  rw [← hu, ← hv, hremain]
  refine ⟨hT, hR, hcut, hlower.trans_lt horder, hhi.trans hceiling, hsq, hsq',
    by linarith only [hsq], by linarith only [hsq'], ?_⟩
  apply (le_div_iff₀ hR).mpr
  linarith only [hT, hlevel, hbefore, hrpos, hspos]

def manuscriptSeedParentCutoff (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  min (cutoff N) ((residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]) ^ (5 / 16 : ℝ))

private theorem row_prod_pos {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) : 0 < t.1 * t.2 := by
  simpa [parentProduct, mul_comm] using (manuscriptSeedParentWindow hN ht).2.1

private theorem row_residual_lt {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    cutoff N < residualLevel (manuscriptPrimeLevel N t) [t.2, t.1] := by
  rw [manuscriptPrimeResidualLevel hN ht]
  have hr := (manuscriptRows_residual_bounds hN ht).1
  have ha : (0 : ℝ) < a := by norm_num [a]
  change (N : ℝ) ^ a < _
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN)
    (by linarith only [hr, ha])

/-- The exact first Buchstab prime window for the original short seed.
The lower endpoint uses the parent residual level, and the upper endpoint
is the common original rough cutoff. -/
theorem manuscriptWSeedPrimes_eq_primeWindow {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    manuscriptWSeedPrimes N t =
      primeWindow ((t.1 * t.2) * N) (manuscriptSeedParentCutoff N t) (cutoff N) := by
  let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD : 0 < D := (Real.rpow_pos_of_pos hNreal _).trans (row_residual_lt hN ht)
  have hrough := P5CausalRhoQuotientBridge.row_multiplier_rough (Finset.mem_filter.mp ht).1
  rw [manuscriptWSeedPrimes_eq_filter hN ht]
  ext q
  constructor
  · intro hq
    obtain ⟨hraw, hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hNdiv, _, hqz⟩ :=
      (mem_roughPrimeUniverse_iff_of_cutoff_le_cap (Nat.le_ceil _)).mp (List.mem_toFinset.mp hraw)
    have hbdiv : ¬ q ∣ t.1 * t.2 := fun hd => (not_le_of_gt hqz) (hrough q hp hd)
    apply mem_primeWindow.mpr
    refine ⟨hp, hp.coprime_iff_not_dvd.mpr (fun hd => (hp.dvd_mul.mp hd).elim hbdiv hNdiv), ?_, hqz⟩
    apply le_trans (min_le_right _ _)
    have hp1 : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
    have hl := Real.log_pos hp1
    change (Real.log D - Real.log (q : ℝ)) / Real.log (q : ℝ) ≤ _ at hs
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hD _) (zero_lt_one.trans hp1)).mp
    rw [Real.log_rpow hD]
    linarith only [(div_le_iff₀ hl).mp hs]
  · intro hq
    obtain ⟨hp, hdiv, hlow, hqz⟩ := mem_primeWindow.mp hq
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((mem_roughPrimeUniverse_iff_of_cutoff_le_cap (Nat.le_ceil _)).mpr
        ⟨hp, fun hd => (hp.coprime_iff_not_dvd.mp hdiv) (dvd_mul_of_dvd_right hd _),
          Nat.cast_nonneg _, hqz⟩), ?_⟩
    have hlo : D ^ (5 / 16 : ℝ) ≤ (q : ℝ) :=
      (min_le_iff.mp hlow).resolve_left (not_le_of_gt hqz)
    have hp1 : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
    have hl := Real.log_pos hp1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hD _) hlo
    rw [Real.log_rpow hD] at hlog
    change (Real.log D - Real.log (q : ℝ)) / Real.log (q : ℝ) ≤ _
    exact (div_le_iff₀ hl).mpr (by linarith only [hlog])

private theorem source_count_le_quotient_add_centre {N b : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hb : ChenPrimeRough z b) :
    (sourceSieveCount N b (b * N) z : ℝ) ≤
      ((chenSiftedQuotientPrimeSource N b z).card : ℝ) + (N.primeFactors.card : ℝ) := by
  let A := (chenAdditivePrimeCarrier N).filter (fun P => ChenQuotient b z (N - P))
  have hsub : sourceSieveCarrier N b (b * N) z ⊆ A ∪ N.primeFactors := by
    intro P hP
    obtain ⟨hmem, hp, hd, hsift⟩ := Finset.mem_filter.mp hP
    have hpN : P < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)) (by
      rintro rfl
      have htwo := (Nat.dvd_prime hp).mp (even_iff_two_dvd.mp he)
      omega)
    by_cases hpdiv : P ∣ N
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpdiv, by omega⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨mem_chenAdditivePrimeCarrier.mpr
        ⟨hpN, hp, hp.coprime_iff_not_dvd.mpr hpdiv⟩, hd, ?_⟩
      intro r hr hrdiv
      by_contra hn
      have hm : r ∣ N - P := by
        simpa only [Nat.mul_div_cancel' hd] using dvd_mul_of_dvd_right hrdiv b
      have hl : (r : ℝ) < z := lt_of_not_ge hn
      have hbd : ¬ r ∣ b := fun hdiv => hn (hb r hr hdiv)
      have hNd : ¬ r ∣ N := by
        intro hdiv
        have hPdiv := Nat.dvd_sub hdiv hm
        rw [Nat.sub_sub_self hpN.le] at hPdiv
        exact hpdiv (((Nat.dvd_prime hp).mp hPdiv).resolve_left hr.ne_one ▸ hdiv)
      exact hsift r hr (hr.coprime_iff_not_dvd.mpr (fun h => (hr.dvd_mul.mp h).elim hbd hNd)) hl hm
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le A N.primeFactors)
  rw [chenSiftedQuotientPrimeSource_card]
  simpa only [sourceSieveCount, Int.cast_natCast, Nat.cast_add, A] using
    (show ((sourceSieveCarrier N b (b * N) z).card : ℝ) ≤
      ((A.card + N.primeFactors.card : ℕ) : ℝ) by exact_mod_cast hc)

private theorem seed_child_residualLevel (N : ℕ) (t : ℕ × ℕ) (q : ℕ) :
    manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ) =
      residualLevel (manuscriptPrimeLevel N t) [t.2, t.1] / (q : ℝ) := by
  simp only [residualLevel, parentProduct, List.prod_cons, List.prod_nil, Nat.mul_one]
  rw [div_div, Nat.cast_mul, mul_comm t.2 t.1]

private theorem seed_child_cutoff_le {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let b := t.1 * t.2
    let Q := manuscriptPrimeLevel N t
    1 < Q / ((b * q : ℕ) : ℝ) ∧
      P2EnhancedTwentyOneSameQWeighted.cutoff Q (b * q) (11 / 5) ≤ (q : ℝ) := by
  dsimp only
  let D := residualLevel (manuscriptPrimeLevel N t) [t.2, t.1]
  have hq' := hq
  rw [manuscriptWSeedPrimes_eq_filter hN ht] at hq'
  obtain ⟨hraw, hs⟩ := Finset.mem_filter.mp hq'
  have hraw' := List.mem_toFinset.mp hraw
  have hpos : (0 : ℝ) < q := by exact_mod_cast (mem_roughPrimeUniverse_prime hraw').pos
  have hqD := (mem_roughPrimeUniverse_upper hraw').trans (row_residual_lt hN ht)
  have hR : 1 < D / (q : ℝ) := (lt_div_iff₀ hpos).mpr (by simpa using hqD)
  rw [P2EnhancedTwentyOneSameQWeighted.cutoff, seed_child_residualLevel]
  refine ⟨hR, ?_⟩
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (mem_roughPrimeUniverse_prime hraw').one_lt)
  have hDpos := hpos.trans hqD
  change (Real.log D - Real.log (q : ℝ)) / Real.log (q : ℝ) ≤ _ at hs
  have h := (div_le_iff₀ hlogq).mp hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hR) _) hpos).mp
  rw [Real.log_rpow (zero_lt_one.trans hR), Real.log_div hDpos.ne' hpos.ne']
  linarith only [h]

/-- Finite seed insertion in the actual sixth lower term. The first count
uses the parent comparison cutoff. In the subtracted seed cost each
marked branch keeps its original common total level, with the genuine
twenty-one terms and their finite corrections. -/
theorem manuscriptRows_lower_of_finite_seed {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (E : ℕ × ℕ → Prop) :
    (∑ t ∈ manuscriptRows N E,
      let b := t.1 * t.2
      let Q := manuscriptPrimeLevel N t
      (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
        (∑ q ∈ manuscriptWSeedPrimes N t,
          (P2EnhancedTwentyOneSameQWeighted.localQuotient N Q (b * q) +
            P2EnhancedTwentyOneSameQWeighted.localCollisions N Q (b * q) +
            P2EnhancedTwentyOneSameQWeighted.localBadPrimes N Q (b * q))) / 5 -
        (N.primeFactors.card : ℝ)) ≤ currentChenUpsilon6 N E := by
  have hN1 : 1 < N := by omega
  have hsub : manuscriptRows N E ⊆ (sixthSupport N).filter (fun t => ¬ E t) := by
    intro t ht
    obtain ⟨hs, hm, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, hm⟩
  calc
    _ ≤ ∑ t ∈ manuscriptRows N E, sixthWeight N t := by
      apply Finset.sum_le_sum
      intro t ht
      let b := t.1 * t.2
      let Q := manuscriptPrimeLevel N t
      let gain := fun q =>
        P2EnhancedTwentyOneSameQWeighted.localQuotient N Q (b * q) +
        P2EnhancedTwentyOneSameQWeighted.localCollisions N Q (b * q) +
        P2EnhancedTwentyOneSameQWeighted.localBadPrimes N Q (b * q)
      have hcut : manuscriptSeedParentCutoff N t ≤ cutoff N := min_le_left _ _
      have hcount := source_buchstab_selected_modulus N b hcut
      rw [← manuscriptWSeedPrimes_eq_primeWindow hN1 ht] at hcount
      have hs (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
          (sourceSieveCount N (b * q) ((b * q) * N) (q : ℝ) : ℝ) ≤ gain q / 5 := by
        obtain ⟨hR, hz⟩ := seed_child_cutoff_le hN1 ht hq
        have hm := sourceSieveCount_antitone N (b * q) ((b * q) * N) hz
        have hstep := P2EnhancedTwentyOneSameQWeighted.local_sameQ_finite N Q (b * q) hR.le
        apply le_trans (Int.cast_le.mpr hm)
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
        simpa only [mul_comm _ (5 : ℝ), gain] using hstep
      have hseed := Finset.sum_le_sum hs
      rw [← Finset.sum_div] at hseed
      have hrough := P5CausalRhoQuotientBridge.row_multiplier_rough (Finset.mem_filter.mp ht).1
      have hparent := source_count_le_quotient_add_centre hN he hrough
      change _ ≤ ((chenSiftedQuotientPrimeSource N b (cutoff N)).card : ℝ)
      change (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
        (∑ q ∈ manuscriptWSeedPrimes N t, gain q) / 5 - (N.primeFactors.card : ℝ) ≤ _
      change (sourceSieveCount N b (b * N) (cutoff N) : ℝ) ≤
        ((chenSiftedQuotientPrimeSource N b (cutoff N)).card : ℝ) + (N.primeFactors.card : ℝ) at hparent
      linarith only [hcount, hseed, hparent]
    _ ≤ currentChenUpsilon6 N E := by
      rw [currentChenUpsilon6_eq_siftedQuotientPrimeSource]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

private theorem seed_mark_prime_ge_next {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    0 < t.1 * t.2 * q ∧ ∀ p ∈ (t.1 * t.2 * q).primeFactors, q ≤ p := by
  have hq' := (mem_primeWindow.mp ((manuscriptWSeedPrimes_eq_primeWindow hN ht) ▸ hq))
  have ht' := (Finset.mem_filter.mp ht).1
  obtain ⟨hmem, hbands⟩ := Finset.mem_filter.mp ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp hmem
  have h1 := (mem_chenAdditivePrimeCarrier.mp ht1).2.1
  have h2 := (mem_chenAdditivePrimeCarrier.mp ht2).2.1
  have hq1 : q ≤ t.1 := by exact_mod_cast (hq'.2.2.2.trans_le hbands.1).le
  have h12 : t.1 ≤ t.2 := by exact_mod_cast (hbands.2.1.trans_le hbands.2.2.1).le
  refine ⟨mul_pos (row_prod_pos hN ht) hq'.1.pos, ?_⟩
  intro p hp
  have ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hpp.dvd_mul.mp hd with hb | hdp
  · rcases hpp.dvd_mul.mp hb with hp1 | hp2
    · rwa [((Nat.dvd_prime h1).mp hp1).resolve_left hpp.ne_one]
    · simpa only [((Nat.dvd_prime h2).mp hp2).resolve_left hpp.ne_one] using hq1.trans h12
  · rw [((Nat.dvd_prime hq'.1).mp hdp).resolve_left hpp.ne_one]

private theorem seed_child_bad_primes_zero {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    P2EnhancedTwentyOneSameQWeighted.localBadPrimes N (manuscriptPrimeLevel N t)
      (t.1 * t.2 * q) = 0 := by
  let d₁ := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let cl := P2EnhancedTwentyOneSameQWeighted.cutoff Q d₁
  obtain ⟨hD, hS⟩ := seed_child_cutoff_le hN ht hq
  obtain ⟨hd, hf⟩ := seed_mark_prime_ge_next hN ht hq
  have hwindow {u : ℝ} (hu : cl u ≤ cl (11 / 5)) :
      fourthRowMotherBadPrime N d₁ (cl (227 / 50)) (cl u) = 0 := by
    unfold fourthRowMotherBadPrime
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hdiv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, _, _, hlt⟩ := mem_primeWindow.mp hp
    have hle : (q : ℝ) ≤ p := by
      exact_mod_cast hf p (Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hd.ne'⟩)
    exact ((not_lt_of_ge (hS.trans hle)) (hlt.trans_le hu)).elim
  have hc (u : ℝ) (h : 11 / 5 ≤ u) : cl u ≤ cl (11 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hD.le (one_div_le_one_div_of_le (by norm_num) h)
  change fourthRowMotherBadPrime N d₁ (cl (227 / 50)) (cl (11 / 5)) +
    fourthRowMotherBadPrime N d₁ (cl (227 / 50)) (cl (29 / 10)) +
    fourthRowMotherBadPrime N d₁ (cl (227 / 50)) (cl (61 / 25)) = 0
  rw [hwindow le_rfl, hwindow (hc _ (by norm_num)),
    hwindow (hc _ (by norm_num)), add_zero, add_zero]

/-- Uniform payment for the original seed collisions on the actual
sixth-row prefixes. Every earliest comparison prime is above a fixed
power, and the three bad-prime windows have no old marked divisor. -/
theorem eventually_manuscriptSeedCount_errors_paid (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      let d₁ := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      P2EnhancedTwentyOneSameQWeighted.localCollisions N Q d₁ +
        P2EnhancedTwentyOneSameQWeighted.localBadPrimes N Q d₁ ≤
        epsilon * P2EnhancedTwentyOneSameQWeighted.Theta N Q {d₁} (fun _ => 1) := by
  let eta : ℝ := a / (227 / 50)
  have ha : 0 < a := by norm_num [a]
  have heta : 0 < eta := div_pos ha (by norm_num)
  obtain ⟨T, hT, hpay⟩ := P2EnhancedCollisionThetaPayment.collision_theta_payment heta heps
  filter_upwards [eventually_ge_atTop T] with N hN
  intro he E t ht q hq
  dsimp only
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hNp := zero_lt_one.trans hNr
  let d₁ := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let R := Q / (d₁ : ℝ)
  obtain ⟨hR, hS⟩ := seed_child_cutoff_le hN1 ht hq
  obtain ⟨hd, hf⟩ := seed_mark_prime_ge_next hN1 ht hq
  have hq' := mem_primeWindow.mp ((manuscriptWSeedPrimes_eq_primeWindow hN1 ht) ▸ hq)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq'.1.pos
  have hRa : (N : ℝ) ^ a ≤ R := by
    change _ ≤ manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    rw [seed_child_residualLevel, manuscriptPrimeResidualLevel hN1 ht]
    apply (le_div_iff₀ hqpos).mpr
    calc
      _ ≤ (N : ℝ) ^ a * (N : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left hq'.2.2.2.le (Real.rpow_nonneg hNp.le _)
      _ = (N : ℝ) ^ (2 * a) := by rw [← Real.rpow_add hNp, two_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr.le (manuscriptRows_residual_bounds hN1 ht).1
  have hmin : (N : ℝ) ^ eta ≤ P2EnhancedTwentyOneSameQWeighted.cutoff Q d₁ (227 / 50) := by
    change _ ≤ R ^ (1 / (227 / 50 : ℝ))
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le _) hRa
      (by norm_num : 0 ≤ 1 / (227 / 50 : ℝ))
    rwa [← Real.rpow_mul hNp.le, mul_one_div] at hh
  have hqmin : (N : ℝ) ^ eta ≤ (q : ℝ) := by
    refine hmin.trans ((Real.rpow_le_rpow_of_exponent_le hR.le ?_).trans hS)
    norm_num
  have hprime p (hp : p ∈ d₁.primeFactors) : (N : ℝ) ^ eta ≤ (p : ℝ) :=
    hqmin.trans (by exact_mod_cast hf p hp)
  have hQN : Q ≤ (N : ℝ) := (manuscriptSeedParentWindow hN1 ht).2.2.2.1
  have hh := hpay N hN he Q {d₁} (fun _ => 1) hQN
    (fun e h => Finset.mem_singleton.mp h ▸ hd)
    (fun _ _ => zero_le_one)
    (fun e h => Finset.mem_singleton.mp h ▸ hR)
    (fun e h p hp => hprime p (Finset.mem_singleton.mp h ▸ hp))
    (fun e h => Finset.mem_singleton.mp h ▸ hmin)
  rw [seed_child_bad_primes_zero hN1 ht hq, add_zero]
  simpa only [P2EnhancedTwentyOneSameQWeighted.weightedCollisions, Finset.sum_singleton, one_mul] using hh

private theorem eventually_seed_centre_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      ((manuscriptRows N E).card : ℝ) * (N.primeFactors.card : ℝ) ≤
        delta * singularNormalization N := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T, hT, hbound⟩ := P2EnhancedCollisionThetaPayment.power_log_error_budget 1
    (C := 4 / Real.log 2) (α := 1 - (h + d)) (ε := delta * twinPrimeConstant)
    (by positivity) (by norm_num [h, d]) (mul_pos hdelta twinPrimeConstant_pos)
  filter_upwards [eventually_ge_atTop T] with N hN
  intro E
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 := zero_lt_one.trans hN1
  let B₀ := Nat.ceil ((N : ℝ) ^ h)
  let B₁ := Nat.ceil ((N : ℝ) ^ d)
  have hsub : manuscriptRows N E ⊆ Finset.range B₀ ×ˢ Finset.range B₁ := by
    intro t ht
    have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
      exact_mod_cast hb.2.1.trans_le (Nat.le_ceil ((N : ℝ) ^ h))),
      Finset.mem_range.mpr (by exact_mod_cast hb.2.2.2.trans_le (Nat.le_ceil ((N : ℝ) ^ d)))⟩
  have hB (u : ℝ) (hu : 0 ≤ u) : (Nat.ceil ((N : ℝ) ^ u) : ℝ) ≤ 2 * (N : ℝ) ^ u := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le u)
    have hu' := Real.one_le_rpow hN1.le hu
    linarith only [h, hu']
  have hcard : ((manuscriptRows N E).card : ℝ) ≤ 4 * (N : ℝ) ^ (h + d) := by
    calc
      _ ≤ (B₀ : ℝ) * B₁ := by
        exact_mod_cast (by simpa only [Finset.card_product, Finset.card_range] using
          Finset.card_le_card hsub : (manuscriptRows N E).card ≤ B₀ * B₁)
      _ ≤ (2 * (N : ℝ) ^ h) * (2 * (N : ℝ) ^ d) :=
        mul_le_mul (hB h (by norm_num [h])) (hB d (by norm_num [d])) (Nat.cast_nonneg _)
          (by positivity)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have hp : (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N (by omega : 0 < N))
  have hpow : (N : ℝ) ^ (h + d) = (N : ℝ) / (N : ℝ) ^ (1 - (h + d)) := by
    have heq : (1 : ℝ) - (1 - (h + d)) = h + d := by ring
    simpa only [heq, Real.rpow_one] using (Real.rpow_sub hN0 1 (1 - (h + d)))
  calc
    _ ≤ 4 * (N : ℝ) ^ (h + d) * (Real.log N / Real.log 2) :=
      mul_le_mul hcard hp (Nat.cast_nonneg _) (by positivity)
    _ = (4 / Real.log 2) * N * Real.log N ^ 1 / (N : ℝ) ^ (1 - (h + d)) := by
      rw [hpow]; ring
    _ ≤ (delta * twinPrimeConstant) * N / Real.log N ^ 2 := hbound N hN
    _ = delta * (twinPrimeConstant * N / Real.log N ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) hdelta.le

/-- After uniform finite corrections, only the actual ordinary and switched
terms of the original seed estimate remain in the sixth-row lower count. -/
theorem eventually_manuscriptRows_lower_of_seed_terms (epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E,
        let b := t.1 * t.2
        let Q := manuscriptPrimeLevel N t
        (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
          (∑ q ∈ manuscriptWSeedPrimes N t,
            (P2EnhancedTwentyOneSameQWeighted.localQuotient N Q (b * q) +
              epsilon * P2EnhancedTwentyOneSameQWeighted.Theta N Q {b * q} (fun _ => 1))) / 5) -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_seed_centre_paid delta hdelta,
    eventually_manuscriptSeedCount_errors_paid epsilon heps] with N hN hcentre hseed
  intro he E
  dsimp only
  have hfinite := manuscriptRows_lower_of_finite_seed hN he E
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hfinite ⊢
  have hcost :
      (∑ t ∈ manuscriptRows N E,
        (∑ q ∈ manuscriptWSeedPrimes N t,
          (P2EnhancedTwentyOneSameQWeighted.localQuotient N (manuscriptPrimeLevel N t)
              (t.1 * t.2 * q) +
            P2EnhancedTwentyOneSameQWeighted.localCollisions N (manuscriptPrimeLevel N t)
              (t.1 * t.2 * q) +
            P2EnhancedTwentyOneSameQWeighted.localBadPrimes N (manuscriptPrimeLevel N t)
              (t.1 * t.2 * q))) / 5) ≤
      ∑ t ∈ manuscriptRows N E,
        (∑ q ∈ manuscriptWSeedPrimes N t,
          (P2EnhancedTwentyOneSameQWeighted.localQuotient N (manuscriptPrimeLevel N t)
              (t.1 * t.2 * q) +
            epsilon * P2EnhancedTwentyOneSameQWeighted.Theta N (manuscriptPrimeLevel N t)
              {t.1 * t.2 * q} (fun _ => 1))) / 5 := by
    apply Finset.sum_le_sum
    intro t ht
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro q hq
    rw [add_assoc]
    exact add_le_add_right (hseed he E t ht q hq) _
  linarith only [hcost, hfinite, hcentre E]

end

end ImbalancedChen.P5U6CausalLevelGeometry
