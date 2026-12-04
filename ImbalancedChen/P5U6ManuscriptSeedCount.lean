import ImbalancedChen.P5U6ManuscriptBuchstabDensity
import ImbalancedChen.CurrentChenInitialSource
import ImbalancedChen.P2EnhancedCollisionThetaPayment
import ImbalancedChen.P2EnhancedSeedSameQFeedbackGeometry
import ImbalancedChen.P2EnhancedTwentyOneManuscript
import MathlibNt.Wu2008DoubleSieve.PhiBuchstab
import MathlibNt.Wu2008DoubleSieve.ReboxingNormalization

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

/-- The actual W2 seed has its own inherited level and parent rough ratio. -/
theorem manuscriptWSeed_feedback_level {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let x := currentChenUpsilon6LogCoordinates N t
    let chi := physicalPrime N q
    let T := x 1 + x 0 + chi
    let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N (manuscriptPrimeLevel N t)
      [t.2, t.1, q]
    physicalLevel (x 0) (x 1) = T + L ∧
      a < L ∧ L / (11 / 5) < chi ∧ 2 ≤ (1 - T) / L := by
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
  have hchiA : chi < a := (manuscriptSeedChild_of_actual_prime hN ht hs hseed).2.2.2
  have hrootBound : 2 * a ≤ residual x := (manuscriptRows_residual_bounds hN ht).1
  have hlarge : a < L := by linarith only [hLsub, hchiA, hrootBound]
  have hpos : 0 < L := (by norm_num [a] : 0 < a).trans hlarge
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
  refine ⟨hlevel, hlarge, ?_, ?_⟩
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
  obtain ⟨hlevel, hlarge, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  have hL : 0 < L := (by norm_num [a] : 0 < a).trans hlarge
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

open P5OriginalActionMassBound (a1 a2 a3) in
/-- The two new W2 pair slots have a common square reserve. In the first
piece the two original level planes give the affine wall in the actual
five prime exponents. -/
theorem manuscriptWSeed_pair_buffered_squares {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {e : ℝ} (heSmall : 2 * e ≤ a / 50) (piece : Fin 4)
    {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ pairChildren 0 piece N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q))
    (hshort : P5OriginalFeedbackDomains.pairProfile parameters piece
      (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5)
    (hwall : piece = 0 →
      let x := currentChenUpsilon6LogCoordinates N t
      let tail := physicalPrime N q + physicalPrime N r.2.val + 2 * physicalPrime N r.1.val
      x 0 + x 1 / 2 + tail ≤ 1 / 2 - 2 * e ∧
        x 0 + (5 / 2) * x 1 + tail ≤ 57 / 64 - 2 * e) :
    let x := currentChenUpsilon6LogCoordinates N t
    let nu := physicalLevel (x 0) (x 1)
    let T := x 1 + x 0 + physicalPrime N q
    let u := physicalPrime N r.1.val
    let v := physicalPrime N r.2.val
    T + 2 * v ≤ nu - 2 * e ∧ T + v + 2 * u ≤ nu - 2 * e ∧
      (T - x 1) + 2 * v ≤ nu - x 1 - 2 * e ∧
      (T - x 1) + v + 2 * u ≤ nu - x 1 - 2 * e := by
  let x := currentChenUpsilon6LogCoordinates N t
  let nu := physicalLevel (x 0) (x 1)
  let T := x 1 + x 0 + physicalPrime N q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := pairPoint Q old r.1.val r.2.val
  obtain ⟨hlevel, hlarge, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  change a < L at hlarge
  change nu = T + L at hlevel
  have ha : 0 < a := by norm_num [a]
  have hL : 0 < L := ha.trans hlarge
  have hbank : P5OriginalActionMassBound.originalW2At 0 = parameters := rfl
  have hm := mem_pairChildren.mp hr
  have hdomain := hm.2.2.2.1
  rw [hbank] at hdomain
  have hz : z ∈ P2EnhancedSeedActualFeedbackAssembly.supportedPair piece := ⟨hdomain, hshort⟩
  obtain ⟨_, _, _, _, hvS, _, _, _, _, _⟩ :=
    all_four_pair_sameQ hlevel hL hchi halpha piece hz
  change L * z 1 < L / (11 / 5 : ℝ) at hvS
  have hfirst : T + 2 * (L * z 1) ≤ nu - 2 * e := by
    linarith only [hlevel, hlarge, hL.le, heSmall, hvS]
  have hsmall : L * z 0 = physicalPrime N r.1.val := relativePrime_physical hm.2.1
  have hlargePrime : L * z 1 = physicalPrime N r.2.val := relativePrime_physical hm.2.1
  have hsecond : T + L * z 1 + 2 * (L * z 0) ≤ nu - 2 * e := by
    by_cases hp : piece = 0
    · obtain ⟨hA, hC⟩ := hwall hp
      have hx := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
      unfold nu T
      apply (le_sub_iff_add_le).2
      rw [physicalLevel_eq_v_of_sixth hx.1 hx.2.2.1, VariableEnvelope.v_eq_min,
        hsmall, hlargePrime]
      apply le_min
      · unfold VariableEnvelope.A
        linarith only [hA]
      · unfold VariableEnvelope.C
        linarith only [hC]
    · have hbound : z 1 + 2 * z 0 ≤ (49 / 50 : ℝ) := by
        fin_cases piece
        · exact (hp rfl).elim
        · have hu : z 0 < a1 parameters := hdomain.2.1
          have hv : z 1 < a3 parameters := hdomain.2.2.2
          norm_num [a1, a3, parameters] at hu hv
          linarith only [hu, hv]
        · have hu : z 0 < z 1 := hdomain.2.1
          have hv : z 1 < a1 parameters := hdomain.2.2
          norm_num [a1, parameters] at hv
          linarith only [hu, hv]
        · have hu : z 0 < a1 parameters := hdomain.2.1
          have hv : z 1 < a2 parameters := hdomain.2.2.2
          norm_num [a1, a2, parameters] at hu hv
          linarith only [hu, hv]
      have hscale := mul_le_mul_of_nonneg_left hbound hL.le
      linarith only [hlevel, hscale, hlarge, heSmall]
  change T + 2 * physicalPrime N r.2.val ≤ nu - 2 * e ∧ _
  rw [← hsmall, ← hlargePrime]
  exact ⟨hfirst, hsecond, by linarith only [hfirst], by linarith only [hsecond]⟩

private theorem manuscriptWSeed_first_pair_box {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ pairChildren 0 0 N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q))
    (hshort : P5OriginalFeedbackDomains.pairProfile parameters 0
      (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5) :
    let p : Fin 5 → ℕ := ![t.2, t.1, q, r.2.val, r.1.val]
    p ∈ actualPrimeBoxTuples N (fun _ => a / 5) (fun _ => d) ∧ StrictAnti p := by
  let p : Fin 5 → ℕ := ![t.2, t.1, q, r.2.val, r.1.val]
  let x := currentChenUpsilon6LogCoordinates N t
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := pairPoint Q old r.1.val r.2.val
  have hx := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
  have ⟨_, hL, _, _⟩ := manuscriptWSeed_feedback_level hN ht hq
  change a < L at hL
  have ha : 0 < a := by norm_num [a]
  have hm := mem_pairChildren.mp hr
  have hratio : (1 / 5 : ℝ) < z 0 := by
    have hd := hm.2.2.2.1
    change P5OriginalActionMassBound.a0 parameters < z 0 ∧ _ at hd
    norm_num [P5OriginalActionMassBound.a0, parameters] at hd
    exact (by norm_num : (1 / 5 : ℝ) < 50 / 227).trans hd.1
  have hmul := mul_le_mul_of_nonneg_left hratio.le (ha.trans hL).le
  have hscale : L * z 0 = physicalPrime N r.1.val := relativePrime_physical hm.2.1
  have hlo : a / 5 ≤ physicalPrime N r.1.val := by
    linarith only [hL, hmul, hscale]
  obtain ⟨_, _, _, hsmall, hlarge, _⟩ := manuscriptWSeed_pair_sameQ hN ht hq 0 hr hshort
  have hq' := hq
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq'
  have hs := mem_singleChildren.mp (Finset.mem_filter.mp hj).1
  have hrow : (t.1, t.2) ∈ manuscriptRows N (fun _ => False) := by
    simp only [manuscriptRows, Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, not_false, ht.2.2⟩
  have hx' := ((mem_manuscriptPrimePairs_iff hN).mp
    ((manuscriptPrimePairs_iff_rows hN ![t.1, t.2]).mpr hrow)).1
  have primeAndNotDvd {m k : ℕ} (hm : m.Prime ∧ m.Coprime (N * k)) : m.Prime ∧ ¬m ∣ N :=
    ⟨hm.1, hm.1.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hm.2).1⟩
  have hp : ∀ i : Fin 5, (p i).Prime ∧ ¬p i ∣ N := by
    intro i
    fin_cases i
    · exact hx' 1
    · exact hx' 0
    · exact primeAndNotDvd hs.1
    · exact primeAndNotDvd hm.1.2
    · exact primeAndNotDvd hm.1.1
  have horder : StrictAnti (actualPrimeTupleLog N p) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    fin_cases i
    · exact hx.2.1.trans_le hx.2.2.1
    · exact hs.2.2.2.1
    · exact hlarge
    · exact hsmall
  have hlo' : a / 5 ≤ actualPrimeTupleLog N p (Fin.last 4) := hlo
  have hhi' : actualPrimeTupleLog N p 0 < d := hx.2.2.2
  exact ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨hp, mem_logPrimeBox.mpr fun i =>
      ⟨hlo'.trans (horder.antitone (Fin.le_last i)), (horder.antitone (Fin.zero_le i)).trans_lt hhi'⟩⟩,
    (actualPrimeTupleLog_strictAnti_iff hN p (fun i => (hp i).1.pos)).mp horder⟩

/-- The supported actual D5 pairs excluded by the two original level
planes have arbitrarily small reciprocal-totient mass. The positive
square reserve is fixed before the target threshold and works under any
deletion mask on the original root rows. -/
theorem exists_manuscriptWSeed_first_pair_wall_mass_lt (eta : ℝ) (heta : 0 < eta) :
    ∃ e : ℝ, 0 < e ∧ 2 * e ≤ a / 50 ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ r ∈ (pairChildren 0 0 N (manuscriptPrimeLevel N t) [t.2, t.1, q]
          (physicalPrime N q)).filter (fun r =>
            P5OriginalFeedbackDomains.pairProfile parameters 0
              (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5 ∧
              let x := currentChenUpsilon6LogCoordinates N t
              physicalLevel (x 0) (x 1) - 2 * e <
                x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val + 2 * physicalPrime N r.1.val),
          1 / (Nat.totient (t.2 * t.1 * q * r.2.val * r.1.val) : ℝ)) < eta := by
  let proj (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let forms (j : Fin 2) := ![(1 / 2 : ℝ), 5 / 2] j • proj 0 + proj 1 + proj 2 + proj 3 + (2 : ℝ) • proj 4
  let caps : Fin 2 → ℝ := ![1 / 2, 57 / 64]
  have hforms (j : Fin 2) : forms j ≠ 0 := by
    intro hz
    have h := congrArg (fun f : (Fin 5 → ℝ) →L[ℝ] ℝ => f ![0, 1, 0, 0, 0]) hz
    change (![(1 / 2 : ℝ), 5 / 2] j * 0 + 1 + 0 + 0 + 2 * 0 : ℝ) = 0 at h
    norm_num at h
  obtain ⟨width, hwidth, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt
    (a := a / 5) (b := d) (by norm_num [a]) (by norm_num [a, d]) forms caps hforms eta heta
  let e := min (width / 2) (a / 100)
  have hbound : 2 * e ≤ width := by linarith only [min_le_left (width / 2) (a / 100)]
  refine ⟨e, lt_min (by positivity) (by norm_num [a]), ?_, ?_⟩
  · linarith only [min_le_right (width / 2) (a / 100)]
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro E
  have hN1 : 1 < N := by omega
  let pairs (t : ℕ × ℕ) (q : ℕ) :=
    (pairChildren 0 0 N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)).filter (fun r =>
      P5OriginalFeedbackDomains.pairProfile parameters 0
        (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5 ∧
        let x := currentChenUpsilon6LogCoordinates N t
        physicalLevel (x 0) (x 1) - 2 * e <
          x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val + 2 * physicalPrime N r.1.val)
  let rows := (manuscriptRows N E).sigma (fun t => (manuscriptWSeedPrimes N t).sigma (pairs t))
  let tuple (b : Σ _ : ℕ × ℕ, Σ _ : ℕ, Fin (N + 1) × Fin (N + 1)) : Fin 5 → ℕ :=
    ![b.1.2, b.1.1, b.2.1, b.2.2.2.val, b.2.2.1.val]
  have hinj : Function.Injective tuple := by
    rintro ⟨⟨a₁, a₂⟩, q, r, s⟩ ⟨⟨b₁, b₂⟩, p, u, v⟩ hb
    have h0 : a₂ = b₂ := congrFun hb 0
    have h1 : a₁ = b₁ := congrFun hb 1
    have h2 : q = p := congrFun hb 2
    have h3 : s = v := Fin.ext (congrFun hb 3)
    have h4 : r = u := Fin.ext (congrFun hb 4)
    subst b₂ b₁ p v u
    rfl
  have hmem (b : Σ _ : ℕ × ℕ, Σ _ : ℕ, Fin (N + 1) × Fin (N + 1)) (hb : b ∈ rows) :
      tuple b ∈ actualPrimeBoxTuples N (fun _ => a / 5) (fun _ => d) ∧ StrictAnti (tuple b) ∧
      actualPrimeTupleLog N (tuple b) ∈ primeAffineWallStrip forms caps width := by
    obtain ⟨t, q, r⟩ := b
    obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp hb
    obtain ⟨hq, hp⟩ := Finset.mem_sigma.mp hrest
    obtain ⟨hr, hshort, hnear⟩ := Finset.mem_filter.mp hp
    have ⟨hbox, hanti⟩ := manuscriptWSeed_first_pair_box hN1 ht hq hr hshort
    refine ⟨hbox, hanti, ?_⟩
    let x := currentChenUpsilon6LogCoordinates N t
    have hx := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN1 ht).1
    have hcap : physicalLevel (x 0) (x 1) = min (VariableEnvelope.A (x 1)) (VariableEnvelope.C (x 1)) := by
      rw [physicalLevel_eq_v_of_sixth hx.1 hx.2.2.1, VariableEnvelope.v_eq_min]
    have hlt := (manuscriptWSeed_pair_sameQ hN1 ht hq 0 hr hshort).2.2.2.2.2.2.1
    change x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val +
      2 * physicalPrime N r.1.val < physicalLevel (x 0) (x 1) at hlt
    change physicalLevel (x 0) (x 1) - 2 * e < x 1 + x 0 + physicalPrime N q +
      physicalPrime N r.2.val + 2 * physicalPrime N r.1.val at hnear
    by_cases hAC : VariableEnvelope.A (x 1) ≤ VariableEnvelope.C (x 1)
    · rw [hcap, min_eq_left hAC] at hlt hnear
      refine ⟨0, ?_⟩
      change |(1 / 2 : ℝ) * x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val +
        2 * physicalPrime N r.1.val - 1 / 2| ≤ width
      unfold VariableEnvelope.A at hlt hnear
      exact abs_le.mpr ⟨by linarith only [hlt, hnear, hbound], by linarith only [hlt, hwidth]⟩
    · rw [hcap, min_eq_right (le_of_not_ge hAC)] at hlt hnear
      refine ⟨1, ?_⟩
      change |(5 / 2 : ℝ) * x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val +
        2 * physicalPrime N r.1.val - 57 / 64| ≤ width
      unfold VariableEnvelope.C at hlt hnear
      exact abs_le.mpr ⟨by linarith only [hlt, hnear, hbound], by linarith only [hlt, hwidth]⟩
  apply lt_of_le_of_lt _ (hmass N hN)
  change (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ r ∈ pairs t q,
    1 / (Nat.totient (t.2 * t.1 * q * r.2.val * r.1.val) : ℝ)) ≤ _
  calc
    _ = ∑ b ∈ rows, 1 / (Nat.totient (b.1.2 * b.1.1 * b.2.1 * b.2.2.2.val * b.2.2.1.val) : ℝ) := by
      simp only [rows, Finset.sum_sigma]
    _ = ∑ b ∈ rows, ∏ i, 1 / ((tuple b i : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro b hb
      have h := actualPrimeBoxTuple_reciprocalTotient (hmem b hb).1 (hmem b hb).2.1.injective
      simpa only [tuple, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, mul_one, mul_assoc] using h
    _ = ∑ p ∈ rows.map ⟨tuple, hinj⟩, ∏ i, 1 / ((p i : ℝ) - 1) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := by
      unfold actualPrimeAffineWallStripMass
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_filter.mpr ⟨(hmem b hb).1, (hmem b hb).2.2⟩
      · intro p hp _
        exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

/-- The first pair piece of the original W2 row, on which the short upper
seed has support. The two appended primes are still the physical ones. -/
def manuscriptWSeedD5Pairs (N : ℕ) (t : ℕ × ℕ) (q : ℕ) :
    Finset (Fin (N + 1) × Fin (N + 1)) :=
  (pairChildren 0 0 N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)).filter
    (fun r => P5OriginalFeedbackDomains.pairProfile parameters 0
      (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5)

private theorem manuscriptWSeedD5Kernel_le {N : ℕ} (hN : 1 < N) (he : Even N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ manuscriptWSeedD5Pairs N t q) :
    let m := t.2 * t.1 * q * r.2.val * r.1.val
    wuSingularSeries (m * N) / ((Nat.totient m : ℝ) * Real.log (manuscriptPrimeLevel N t / m)) ≤
      (32 / (a / 5)) * (singularSeries N / Real.log (N : ℝ)) * (1 / (Nat.totient m : ℝ)) := by
  let m := t.2 * t.1 * q * r.2.val * r.1.val
  let Q := manuscriptPrimeLevel N t
  let p : Fin 5 → ℕ := ![t.2, t.1, q, r.2.val, r.1.val]
  obtain ⟨hchild, hshort⟩ := Finset.mem_filter.mp hr
  have hbox := (manuscriptWSeed_first_pair_box hN ht hq hchild hshort).1
  have hmem := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hbox
  have hsmall : a / 5 ≤ physicalPrime N r.1.val := (mem_logPrimeBox.mp hmem.2 (Fin.last 4)).1
  have hlogN := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hN0 : 0 < N := by omega
  have hpos : 0 < m := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hmem.1 0).1.pos
      (hmem.1 1).1.pos) (hmem.1 2).1.pos) (hmem.1 3).1.pos) (hmem.1 4).1.pos
  have ht0 : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hR := manuscriptWSeed_pair_sameQ hN ht hq 0 hchild hshort
  have hlogQ : (a / 5) * Real.log (N : ℝ) ≤ Real.log (Q / m) := by
    have hres : a / 5 ≤ P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q
        (pairWord [t.2, t.1, q] r.1.val r.2.val) := by
      linarith only [hR.1, hR.2.2.2.2.2.2.1, hsmall]
    have h := (le_div_iff₀ hlogN).mp hres
    simpa only [m, P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, pairWord,
      parentProduct, List.cons_append, List.nil_append, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc] using h
  have hseries : wuSingularSeries (m * N) ≤ 32 * singularSeries N := by
    have hdouble {n b : ℕ} (hn : 0 < n) (hp : b.Prime) (hb : 2 < b) :
        wuSingularSeries (b * n) ≤ 2 * wuSingularSeries n := by
      have hs := (wuSingularSeries_pos _ hn).le
      by_cases hdiv : b ∣ n
      · rw [wuSingularSeries_mul_prime_of_dvd hn hp hdiv]
        linarith only [hs]
      · rw [wuSingularSeries_mul_prime_of_not_dvd hn hp hb hdiv]
        rw [mul_comm (2 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ hs
        have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
        apply (div_le_iff₀ (by linarith only [hb3] : 0 < (b : ℝ) - 2)).mpr
        linarith only [hb3]
    have hlist (l : List ℕ) (hl : ∀ b ∈ l, b.Prime ∧ 2 < b) :
        0 < l.prod ∧ wuSingularSeries (l.prod * N) ≤ (2 : ℝ) ^ l.length * wuSingularSeries N := by
      induction l with
      | nil => simp
      | cons b l ih =>
        have hb := hl b (List.mem_cons_self)
        obtain ⟨hlpos, hle⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        refine ⟨Nat.mul_pos hb.1.pos hlpos, ?_⟩
        rw [List.prod_cons, mul_assoc, List.length_cons, pow_succ]
        exact (hdouble (Nat.mul_pos hlpos hN0) hb.1 hb.2).trans (by
          rw [mul_right_comm, mul_comm _ (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hle (by norm_num))
    have hall (b : ℕ) (hb : b ∈ List.ofFn p) : b.Prime ∧ 2 < b := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      obtain ⟨hp, hdiv⟩ := hmem.1 i
      refine ⟨hp, lt_of_le_of_ne hp.two_le ?_⟩
      intro h
      exact hdiv (h ▸ even_iff_two_dvd.mp he)
    have h := (hlist (List.ofFn p) hall).2
    rw [wuSingularSeries_eq_liu N hN0, ← currentChen_singularSeries_eq_liuSingularSeries] at h
    simpa only [m, List.prod_ofFn, List.length_ofFn, p, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_assoc, show (2 : ℝ)^5 = 32 by norm_num]
      using h
  have hmin : 0 < (a / 5) * Real.log (N : ℝ) := mul_pos (by norm_num [a]) hlogN
  change wuSingularSeries (m * N) / ((Nat.totient m : ℝ) * Real.log (Q / m)) ≤ _
  calc
    _ ≤ (32 * singularSeries N) / ((Nat.totient m : ℝ) * Real.log (Q / m)) :=
      div_le_div_of_nonneg_right hseries (mul_pos ht0 (hmin.trans_le hlogQ)).le
    _ ≤ (32 * singularSeries N) / ((Nat.totient m : ℝ) * ((a / 5) * Real.log (N : ℝ))) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (singularSeries_pos N).le)
        (mul_pos ht0 hmin) (mul_le_mul_of_nonneg_left hlogQ ht0.le)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

/-- The first actual W2 pair term may be restricted to the buffered
square with arbitrarily small loss in the original same-Q mean kernel.
The kernel includes the full singular series and the physical modulus. -/
theorem exists_manuscriptWSeedD5_trim_mean (eta : ℝ) (heta : 0 < eta) :
    ∃ e : ℝ, 0 < e ∧ 2 * e ≤ a / 50 ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let keep (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1) × Fin (N + 1)) :=
        let x := currentChenUpsilon6LogCoordinates N t
        x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val + 2 * physicalPrime N r.1.val ≤
          physicalLevel (x 0) (x 1) - 2 * e
      let weight (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1) × Fin (N + 1)) :=
        let m := t.2 * t.1 * q * r.2.val * r.1.val
        wuSingularSeries (m * N) / ((Nat.totient m : ℝ) * Real.log (manuscriptPrimeLevel N t / m))
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ r ∈ manuscriptWSeedD5Pairs N t q, weight t q r) -
          eta * manuscriptMass N * (singularSeries N / Real.log (N : ℝ)) ≤
        ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ r ∈ (manuscriptWSeedD5Pairs N t q).filter (keep t q), weight t q r := by
  let C := (32 : ℝ) / (a / 5)
  have hC : 0 < C := by norm_num [C, a]
  obtain ⟨m₀, hm₀, hfloor⟩ := exists_eventually_manuscriptMass_pos_floor
  obtain ⟨e, he, heSmall, hmass⟩ := exists_manuscriptWSeed_first_pair_wall_mass_lt
    (eta * m₀ / C) (div_pos (mul_pos heta hm₀) hC)
  refine ⟨e, he, heSmall, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), hmass, hfloor] with N hN hmassN hfloorN
  intro hEven E
  let keep (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1) × Fin (N + 1)) :=
    let x := currentChenUpsilon6LogCoordinates N t
    x 1 + x 0 + physicalPrime N q + physicalPrime N r.2.val + 2 * physicalPrime N r.1.val ≤
      physicalLevel (x 0) (x 1) - 2 * e
  let weight (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1) × Fin (N + 1)) :=
    let m := t.2 * t.1 * q * r.2.val * r.1.val
    wuSingularSeries (m * N) / ((Nat.totient m : ℝ) * Real.log (manuscriptPrimeLevel N t / m))
  let base (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1) × Fin (N + 1)) :=
    1 / (Nat.totient (t.2 * t.1 * q * r.2.val * r.1.val) : ℝ)
  let bad (t : ℕ × ℕ) (q : ℕ) := (manuscriptWSeedD5Pairs N t q).filter (fun r => ¬ keep t q r)
  let V := singularSeries N / Real.log (N : ℝ)
  have hV : 0 ≤ V := div_nonneg (singularSeries_pos N).le
    (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)).le
  have hmassBad : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ r ∈ bad t q, base t q r) < eta * m₀ / C := by
    simpa only [bad, manuscriptWSeedD5Pairs, keep, Finset.filter_filter, not_le, and_comm, base]
      using hmassN E
  have hbad : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ r ∈ bad t q, weight t q r) ≤ eta * manuscriptMass N * V := by
    calc
      _ ≤ ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            ∑ r ∈ bad t q, (C * V) * base t q r := by
        exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun q hq =>
          Finset.sum_le_sum fun r hr => manuscriptWSeedD5Kernel_le hN hEven ht hq (Finset.mem_filter.mp hr).1
      _ = (C * V) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            ∑ r ∈ bad t q, base t q r) := by simp only [Finset.mul_sum]
      _ ≤ (C * V) * (eta * m₀ / C) := mul_le_mul_of_nonneg_left hmassBad.le (mul_nonneg hC.le hV)
      _ = eta * m₀ * V := by field_simp [hC.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloorN heta.le) hV
  have hsplit : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ r ∈ (manuscriptWSeedD5Pairs N t q).filter (keep t q), weight t q r) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ r ∈ bad t q, weight t q r) =
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ r ∈ manuscriptWSeedD5Pairs N t q, weight t q r) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_filter_add_sum_filter_not (manuscriptWSeedD5Pairs N t q) (keep t q) (weight t q)
  change (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    ∑ r ∈ manuscriptWSeedD5Pairs N t q, weight t q r) - eta * manuscriptMass N * V ≤ _
  linarith only [hsplit, hbad]

theorem nested_buchstab_physical_exponents {N : ℕ}
    {Q chi bound : ℝ} {old : List ℕ} {rule : P2EnhancedLowerPrimeChildCarriers.SingleRule}
    {r s : Fin (N + 1)}
    (hr : r ∈ singleChildren rule N Q old chi)
    (hs : s ∈ singleChildren (.buchstab false bound) N Q (singleWord old r.val)
      (physicalPrime N r.val))
    (hw : 1 ≤ buchstabArgument Q (singleWord old r.val) s.val) :
    let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
    let z := relativePrime Q old r.val
    let parent := singleWord old r.val
    let w := buchstabArgument Q parent s.val
    L * z = physicalPrime N r.val ∧
      L * (1 - z) / (w + 1) = physicalPrime N s.val ∧
      P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) =
        L * (1 - z) * w / (w + 1) := by
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := relativePrime Q old r.val
  let parent := singleWord old r.val
  let w := buchstabArgument Q parent s.val
  have hu : L * z = physicalPrime N r.val :=
    relativePrime_physical (mem_singleChildren.mp hr).2.1
  have hparent : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q parent = L * (1 - z) := by
    rw [(single_actual_residual hr).2.2, ← hu]
    ring
  have hlog : 0 < Real.log (s.val : ℝ) := Real.log_pos
    (by exact_mod_cast (mem_singleChildren.mp hs).1.1.one_lt)
  have hwLog : w * Real.log (s.val : ℝ) =
      Real.log (residualLevel Q parent) - Real.log (s.val : ℝ) :=
    div_mul_cancel₀ _ hlog.ne'
  change 1 ≤ w at hw
  have hwp : w + 1 ≠ 0 := by linarith only [hw]
  have hv : L * (1 - z) / (w + 1) = physicalPrime N s.val := by
    rw [← hparent]
    apply (div_eq_iff hwp).mpr
    unfold P2EnhancedLowerPrimeChildGeometry.physicalLevel physicalPrime
    rw [div_mul_eq_mul_div]
    congr 1
    nlinarith only [hwLog]
  refine ⟨hu, hv, ?_⟩
  change P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) =
    L * (1 - z) * w / (w + 1)
  rw [(single_actual_residual hs).2.2, hparent, ← hv]
  field_simp [hwp]
  ring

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
  obtain ⟨hlevel, hlarge, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  have hL : 0 < L := (by norm_num [a] : 0 < a).trans hlarge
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
  obtain ⟨hu, hv, hremain⟩ := nested_buchstab_physical_exponents hr hs hw1
  have hlog : 0 < Real.log (s.val : ℝ) := Real.log_pos
    (by exact_mod_cast (mem_singleChildren.mp hs).1.1.one_lt)
  change L * z = physicalPrime N r.val at hu
  change L * (1 - z) / (w + 1) = physicalPrime N s.val at hv
  change P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) =
    L * (1 - z) * w / (w + 1) at hremain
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

/-- The original singleton and its nested Buchstab child have a common
reserve in both full-prefix and selected-prefix squares. -/
theorem manuscriptWSeed_singleton_nested_buffered_squares {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) {e : ℝ} (heSmall : 2 * e ≤ a / 50)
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
    T + 2 * u ≤ nu - 2 * e ∧ T + u + 2 * v ≤ nu - 2 * e ∧
      (T - x 1) + 2 * u ≤ nu - x 1 - 2 * e ∧
      (T - x 1) + u + 2 * v ≤ nu - x 1 - 2 * e := by
  let x := currentChenUpsilon6LogCoordinates N t
  let nu := physicalLevel (x 0) (x 1)
  let T := x 1 + x 0 + physicalPrime N q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let parent := singleWord old r.val
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let z := relativePrime Q old r.val
  let w := buchstabArgument Q parent s.val
  obtain ⟨hlevel, hlarge, _, _⟩ := manuscriptWSeed_feedback_level hN ht hq
  change nu = T + L at hlevel
  change a < L at hlarge
  have hL : 0 < L := (by norm_num [a] : 0 < a).trans hlarge
  have hdom : z ∈ P5OriginalActionMassBound.W2SingletonDomain parameters piece :=
    (mem_singleChildren.mp hr).2.2.1
  rw [P2EnhancedSeedSingletonPrimitive.original_singleton_domain] at hdom
  have hz : z ≤ (5 / 11 : ℝ) :=
    hdom.2.le.trans (P2EnhancedSeedSingletonPrimitive.literal_bounds piece).2.2.2.1
  have hlo : P2EnhancedSeedSingletonPrimitive.profile z - 1 ≤ w :=
    (mem_singleChildren.mp hs).2.2.1.2.1
  have hw : (7 / 5 : ℝ) ≤ w := by
    unfold P2EnhancedSeedSingletonPrimitive.profile P2EnhancedSeedSingletonPrimitive.s0 at hlo
    linarith only [hlo, hz]
  have hwp : 0 < w + 1 := by linarith only [hw]
  obtain ⟨hu, hv, hR⟩ := nested_buchstab_physical_exponents hr hs
    (show 1 ≤ w by linarith only [hw])
  change L * z = physicalPrime N r.val at hu
  change L * (1 - z) / (w + 1) = physicalPrime N s.val at hv
  change P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) =
    L * (1 - z) * w / (w + 1) at hR
  have hvLo : L / 6 ≤ L * (1 - z) / (w + 1) := by
    apply (le_div_iff₀ hwp).mpr
    have htop := mul_le_mul_of_nonneg_left (show w + 1 ≤ 16 / 5 by
      change w ≤ 11 / 5 at hshort
      linarith only [hshort]) (div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 6))
    have hbot := mul_le_mul_of_nonneg_left (show (6 / 11 : ℝ) ≤ 1 - z by
      linarith only [hz]) hL.le
    linarith only [htop, hbot, hL.le]
  have hfirst : T + 2 * physicalPrime N r.val ≤ nu - 2 * e := by
    rw [← hu]
    have hscaled := mul_le_mul_of_nonneg_left hz hL.le
    linarith only [hlevel, hlarge, hL.le, heSmall, hscaled]
  have hpay : 2 * e ≤ L * (1 - z) / (w + 1) * (w - 1) := calc
    _ ≤ (L / 6) * (2 / 5) := by linarith only [heSmall, hlarge, hL.le]
    _ ≤ (L * (1 - z) / (w + 1)) * (2 / 5) :=
      mul_le_mul_of_nonneg_right hvLo (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hw])
      ((div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 6)).trans hvLo)
  have hremain : physicalPrime N s.val + 2 * e ≤
      P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) := by
    rw [← hv, hR, show L * (1 - z) * w / (w + 1) = (L * (1 - z) / (w + 1)) * w by ring]
    nlinarith only [hpay]
  have htotal : nu = T + physicalPrime N r.val + physicalPrime N s.val +
      P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val) :=
    (manuscriptWSeed_singleton_nested_sameQ hN ht hq piece hr hs hshort).1
  have hsecond : T + physicalPrime N r.val + 2 * physicalPrime N s.val ≤ nu - 2 * e := by
    linarith only [htotal, hremain]
  change T + 2 * physicalPrime N r.val ≤ nu - 2 * e ∧ _
  exact ⟨hfirst, hsecond, by linarith only [hfirst], by linarith only [hsecond]⟩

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

/-- A short seed's comparison cutoff stays below the actual third prime
for every larger argument in the original comparison. -/
theorem manuscriptWSeed_comparison_cutoff_le {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {s : ℝ} (hs : 11 / 5 ≤ s) :
    P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) s ≤ (q : ℝ) := by
  obtain ⟨hR, hstop⟩ := seed_child_cutoff_le hN ht hq
  exact (Real.rpow_le_rpow_of_exponent_le hR.le
    (one_div_le_one_div_of_le (by norm_num) hs)).trans hstop

private theorem manuscriptRows_lower_of_seed_bound {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (E : ℕ × ℕ → Prop) (cost : (ℕ × ℕ) → ℕ → ℝ)
    (hcost : ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      5 * (sourceSieveCount N (t.1 * t.2 * q) (t.1 * t.2 * q * N) (q : ℝ) : ℝ) ≤ cost t q) :
    (∑ t ∈ manuscriptRows N E,
      let b := t.1 * t.2
      (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
        (∑ q ∈ manuscriptWSeedPrimes N t, cost t q) / 5 -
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
      have hcut : manuscriptSeedParentCutoff N t ≤ cutoff N := min_le_left _ _
      have hcount := source_buchstab_selected_modulus N b hcut
      rw [← manuscriptWSeedPrimes_eq_primeWindow hN1 ht] at hcount
      have hs (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
          (sourceSieveCount N (b * q) ((b * q) * N) (q : ℝ) : ℝ) ≤ cost t q / 5 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
        simpa only [mul_comm _ (5 : ℝ)] using hcost t ht q hq
      have hseed := Finset.sum_le_sum hs
      rw [← Finset.sum_div] at hseed
      have hrough := P5CausalRhoQuotientBridge.row_multiplier_rough (Finset.mem_filter.mp ht).1
      have hparent := source_count_le_quotient_add_centre hN he hrough
      change _ ≤ ((chenSiftedQuotientPrimeSource N b (cutoff N)).card : ℝ)
      change (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
        (∑ q ∈ manuscriptWSeedPrimes N t, cost t q) / 5 - (N.primeFactors.card : ℝ) ≤ _
      change (sourceSieveCount N b (b * N) (cutoff N) : ℝ) ≤
        ((chenSiftedQuotientPrimeSource N b (cutoff N)).card : ℝ) + (N.primeFactors.card : ℝ) at hparent
      linarith only [hcount, hseed, hparent]
    _ ≤ currentChenUpsilon6 N E := by
      rw [currentChenUpsilon6_eq_siftedQuotientPrimeSource]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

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
  apply manuscriptRows_lower_of_seed_bound hN he E
  intro t ht q hq
  let b := t.1 * t.2
  let Q := manuscriptPrimeLevel N t
  obtain ⟨hR, hz⟩ := seed_child_cutoff_le (by omega : 1 < N) ht hq
  have hm := sourceSieveCount_antitone N (b * q) ((b * q) * N) hz
  exact (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hm) (by norm_num)).trans
    (P2EnhancedTwentyOneSameQWeighted.local_sameQ_finite N Q (b * q) hR.le)

/-- The three literal seed labels are target-coprime primes. -/
theorem manuscriptWSeed_prefix_prime_coprime {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (i : Fin 3) :
    let p := (![t.1, t.2, q] : Fin 3 → ℕ) i
    p.Prime ∧ p.Coprime N := by
  obtain ⟨hmem, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hmem
  have hq' := mem_primeWindow.mp ((manuscriptWSeedPrimes_eq_primeWindow hN ht) ▸ hq)
  fin_cases i
  · exact (mem_chenAdditivePrimeCarrier.mp h₁).2
  · exact (mem_chenAdditivePrimeCarrier.mp h₂).2
  · exact ⟨hq'.1, hq'.2.1.of_dvd_right (dvd_mul_left _ _)⟩

theorem seed_mark_prime_ge_next {N : ℕ} (hN : 1 < N)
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

/-- The actual short seed supplies the uniform lower cutoff and all
same-level bounds for its native three-window comparison. -/
theorem manuscriptWSeed_comparison_admitted {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let eta : ℝ := a / (227 / 50)
    let d₁ := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    0 < d₁ ∧ 1 < Q / d₁ ∧ Q ≤ (N : ℝ) ∧
      (∀ p ∈ d₁.primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) ∧
      (N : ℝ) ^ eta ≤ P2EnhancedTwentyOneSameQWeighted.cutoff Q d₁ (227 / 50) ∧
      P2EnhancedTwentyOneSameQWeighted.cutoff Q d₁ (227 / 50) ≤ cutoff N := by
  let eta : ℝ := a / (227 / 50)
  let d₁ := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let R := Q / (d₁ : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  obtain ⟨hR, hS⟩ := seed_child_cutoff_le hN ht hq
  obtain ⟨hd, hf⟩ := seed_mark_prime_ge_next hN ht hq
  have hq' := mem_primeWindow.mp ((manuscriptWSeedPrimes_eq_primeWindow hN ht) ▸ hq)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq'.1.pos
  have hRa : (N : ℝ) ^ a ≤ R := by
    change _ ≤ manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    rw [seed_child_residualLevel, manuscriptPrimeResidualLevel hN ht]
    apply (le_div_iff₀ hqpos).mpr
    calc
      _ ≤ (N : ℝ) ^ a * (N : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left hq'.2.2.2.le (Real.rpow_nonneg hNp.le _)
      _ = (N : ℝ) ^ (2 * a) := by rw [← Real.rpow_add hNp, two_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr.le (manuscriptRows_residual_bounds hN ht).1
  have hmin : (N : ℝ) ^ eta ≤ P2EnhancedTwentyOneSameQWeighted.cutoff Q d₁ (227 / 50) := by
    change _ ≤ R ^ (1 / (227 / 50 : ℝ))
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le _) hRa
      (by norm_num : 0 ≤ 1 / (227 / 50 : ℝ))
    rwa [← Real.rpow_mul hNp.le, mul_one_div] at hh
  have hzq := manuscriptWSeed_comparison_cutoff_le hN ht hq (by norm_num : (11 / 5 : ℝ) ≤ 227 / 50)
  have hqmin := hmin.trans hzq
  exact ⟨hd, hR, (manuscriptSeedParentWindow hN ht).2.2.2.1,
    fun p hp => hqmin.trans (by exact_mod_cast hf p hp), hmin, hzq.trans hq'.2.2.2.le⟩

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
  let d₁ := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  obtain ⟨hd, hR, hQN, hprime, hmin, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hh := hpay N hN he Q {d₁} (fun _ => 1) hQN
    (fun e h => Finset.mem_singleton.mp h ▸ hd)
    (fun _ _ => zero_le_one)
    (fun e h => Finset.mem_singleton.mp h ▸ hR)
    (fun e h p hp => by
      obtain rfl := Finset.mem_singleton.mp h
      exact hprime p hp)
    (fun e h => Finset.mem_singleton.mp h ▸ hmin)
  rw [seed_child_bad_primes_zero hN1 ht hq, add_zero]
  simpa only [P2EnhancedTwentyOneSameQWeighted.weightedCollisions, Finset.sum_singleton, one_mul] using hh

/-- The original twenty-one occurrences on the actual short seed,
with the manuscript's literal cofactor tests and endpoint conventions. -/
def manuscriptWSeedTwentyOne (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let b := t.1 * t.2 * q
  let z := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
  P2EnhancedTwentyOneManuscript.manuscriptLocal N b
    (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5))

private theorem seed_relativePrime_cutoff_iff {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {p : ℕ} (hp : 0 < p) (s : ℝ) :
    let Q := manuscriptPrimeLevel N t
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff Q (t.1 * t.2 * q) s
    let x := relativePrime Q [t.2, t.1, q] p
    (cut < (p : ℝ) ↔ 1 / s < x) ∧ ((p : ℝ) < cut ↔ x < 1 / s) := by
  let R := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
  have hR : 1 < R := (seed_child_cutoff_le hN ht hq).1
  have hpos := zero_lt_one.trans hR
  have hlevel : residualLevel (manuscriptPrimeLevel N t) [t.2, t.1, q] = R := by
    simp only [R, residualLevel, parentProduct, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc, mul_left_comm]
  dsimp only
  unfold relativePrime P2EnhancedTwentyOneSameQWeighted.cutoff
  rw [hlevel]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcut := Real.rpow_pos_of_pos hpos (1 / s)
  constructor
  · rw [lt_div_iff₀ (Real.log_pos hR), ← Real.log_rpow hpos, Real.log_lt_log_iff hcut hp']
  · rw [div_lt_iff₀ (Real.log_pos hR), ← Real.log_rpow hpos, Real.log_lt_log_iff hp' hcut]

/-- The actual first two feedback pair branches are located at the
physical endpoints of their ordinary Gamma5 and Gamma6 carriers. -/
theorem manuscriptWSeed_gamma56_child_windows {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 2) {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ pairChildren 0 (piece.castLE (by decide : 2 ≤ 4)) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let b := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
    let z := cut (227 / 50)
    let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) piece)
    let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) piece)
    let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) piece)
    r.1.val ∈ primeWindow 1 z u ∧ r.2.val ∈ primeWindow 1 v w ∧
      r.1.val < r.2.val ∧ z < (r.1.val : ℝ) ∧ v < (r.2.val : ℝ) := by
  intro b cut z u v w
  have hm := mem_pairChildren.mp hr
  have hsmall (s : ℝ) := seed_relativePrime_cutoff_iff hN ht hq hm.1.1.1.pos s
  have hlarge (s : ℝ) := seed_relativePrime_cutoff_iff hN ht hq hm.1.2.1.pos s
  have ⟨hsmallLo, hsmallHi, hlargeLo, hlargeHi⟩ :
      z < (r.1.val : ℝ) ∧ (r.1.val : ℝ) < u ∧ v < (r.2.val : ℝ) ∧ (r.2.val : ℝ) < w := by
    have hd := hm.2.2.2.1
    fin_cases piece
    · exact ⟨(hsmall (227 / 50)).1.mpr hd.1, (hsmall (29 / 10)).2.mpr (hd.2.1.trans hd.2.2.1),
        (hlarge (227 / 50)).1.mpr (hd.1.trans hd.2.1), (hlarge (29 / 10)).2.mpr hd.2.2.1⟩
    · exact ⟨(hsmall (227 / 50)).1.mpr hd.1, (hsmall (353 / 100)).2.mpr hd.2.1,
        (hlarge (29 / 10)).1.mpr hd.2.2.1, (hlarge (61 / 25)).2.mpr hd.2.2.2⟩
  have hleft := mem_primeWindow.mpr ⟨hm.1.1.1, Nat.coprime_one_right _, hsmallLo.le, hsmallHi⟩
  have hright := mem_primeWindow.mpr ⟨hm.1.2.1, Nat.coprime_one_right _, hlargeLo.le, hlargeHi⟩
  exact ⟨hleft, hright, hm.2.2.1, hsmallLo, hlargeLo⟩

open P2EnhancedTwentyOneManuscript (manuscriptPair) in
open P2EnhancedTwentyOneTrimError (cleanCount) in
/-- The chosen actual D5 or D6 pairs are a subfamily of the corresponding
positive Gamma5 or Gamma6 occurrence. The complement retains its original
cost, cutoff, cofactor and open endpoints. The choice may include a buffer. -/
theorem manuscriptWSeed_gamma56_split {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 2) (F : Finset (Fin (N + 1) × Fin (N + 1)))
    (hF : F ⊆ pairChildren 0 (piece.castLE (by decide : 2 ≤ 4)) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let b := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
    let z := cut (227 / 50)
    let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) piece)
    let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) piece)
    let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) piece)
    let A := (primeWindow 1 v w ×ˢ primeWindow 1 z u).filter (fun p : ℕ × ℕ =>
      p.2 < p.1 ∧ z < (p.2 : ℝ) ∧ v < (p.1 : ℝ))
    manuscriptPair N b z u v w = (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) z) +
      ∑ p ∈ A \ F.image (fun r => (r.2.val, r.1.val)), cleanCount N b (b * p.2 * p.1) z := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let cut := P2EnhancedTwentyOneSameQWeighted.cutoff Q b
  let z := cut (227 / 50)
  let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) piece)
  let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) piece)
  let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) piece)
  let A := (primeWindow 1 v w ×ˢ primeWindow 1 z u).filter (fun p : ℕ × ℕ =>
    p.2 < p.1 ∧ z < (p.2 : ℝ) ∧ v < (p.1 : ℝ))
  let toPair : (Fin (N + 1) × Fin (N + 1)) ↪ (ℕ × ℕ) :=
    ⟨fun r => (r.2.val, r.1.val), fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.snd h))
      (Fin.ext (congrArg Prod.fst h))⟩
  have hmap : F.map toPair = F.image (fun r => (r.2.val, r.1.val)) := by
    rw [Finset.map_eq_image]
    rfl
  have hsub : F.map toPair ⊆ A := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hleft, hright, hord, hsmallLo, hlargeLo⟩ :=
      manuscriptWSeed_gamma56_child_windows hN ht hq piece (hF hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hright, hleft⟩,
      hord, hsmallLo, hlargeLo⟩
  let f (p : ℕ × ℕ) := cleanCount N b (b * p.2 * p.1) z
  change manuscriptPair N b z u v w = (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) z) +
    ∑ p ∈ A \ F.image (fun r => (r.2.val, r.1.val)), f p
  calc
    _ = ∑ p ∈ A, f p := by simp only [manuscriptPair, A, f, Finset.sum_filter, Finset.sum_product]
    _ = (∑ p ∈ A \ F.map toPair, f p) + ∑ p ∈ F.map toPair, f p := (Finset.sum_sdiff hsub).symm
    _ = _ := by
      rw [Finset.sum_map, hmap, add_comm]
      rfl

open P2EnhancedTwentyOneManuscriptWords (manuscriptTuples manuscriptBox edge) in
/-- Each actual D7/D8 feedback word belongs to its original moving
Gamma7/Gamma8 carrier, with the smaller prime first. -/
theorem manuscriptWSeed_gamma78_child_word {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 2) {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ pairChildren 0 (Fin.natAdd 2 piece) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let B := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) B
    [r.1.val, r.2.val] ∈ manuscriptTuples (cut (227 / 50)) (cut (353 / 100))
      (cut (29 / 10)) (cut (61 / 25)) (cut (11 / 5)) (7 + piece.val) := by
  intro b cut
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  let i := 7 + piece.val
  let A := manuscriptTuples z₀ z₁ z₂ z₃ z₄ i
  change [r.1.val, r.2.val] ∈ A
  obtain ⟨h01, h12, h23, h34⟩ :=
    P2EnhancedTwentyOneSameQWeighted.cutoff_order (manuscriptPrimeLevel N t) b
    (seed_child_cutoff_le hN ht hq).1.le
  have hm := mem_pairChildren.mp hr
  have hsmall (s : ℝ) := seed_relativePrime_cutoff_iff hN ht hq hm.1.1.1.pos s
  have hlarge (s : ℝ) := seed_relativePrime_cutoff_iff hN ht hq hm.1.2.1.pos s
  have hlo : z₀ < (r.1.val : ℝ) := by
    apply (hsmall (227 / 50)).1.mpr
    have hd := hm.2.2.2.1
    fin_cases piece <;> exact hd.1
  have hhi : (r.2.val : ℝ) < z₂ := by
    have hd := hm.2.2.2.1
    fin_cases piece
    · exact ((hlarge (353 / 100)).2.mpr hd.2.2).trans_le h12
    · exact (hlarge (29 / 10)).2.mpr hd.2.2.2
  have hlt : (r.1.val : ℝ) < r.2.val := by exact_mod_cast hm.2.2.1
  have htop : (r.2.val : ℝ) < z₄ + 1 := (hhi.trans_le (h23.trans h34)).trans (lt_add_one z₄)
  have hp := mem_primeWindow.mpr ⟨hm.1.1.1, Nat.coprime_one_right _, hlo.le, hlt.trans htop⟩
  have hr' := mem_primeWindow.mpr ⟨hm.1.2.1, Nat.coprime_one_right _, (hlo.trans hlt).le, htop⟩
  have hlen : (manuscriptBox i).length = 2 := by fin_cases piece <;> rfl
  unfold A manuscriptTuples
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [hlen, secondFunctionalMother_tuple_mem]
    change [r.1.val, r.2.val].length = 2 ∧ [r.1.val, r.2.val].Pairwise (· < ·) ∧
      ∀ p ∈ [r.1.val, r.2.val], p ∈ primeWindow 1 z₀ (z₄ + 1)
    exact ⟨rfl, by simpa using hm.2.2.1, by simpa using And.intro hp hr'⟩
  · have hd := hm.2.2.2.1
    fin_cases piece
    · have hlargeHi : (r.2.val : ℝ) < z₁ := (hlarge (353 / 100)).2.mpr hd.2.2
      exact .cons ⟨hlo, hlt.trans hlargeHi⟩ (.cons ⟨hlo.trans hlt, hlargeHi⟩ .nil)
    · exact .cons ⟨hlo, (hsmall (353 / 100)).2.mpr hd.2.1⟩
        (.cons ⟨(hlarge (353 / 100)).1.mpr hd.2.2.1, hhi⟩ .nil)

open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma manuscriptTuples manuscriptBox edge) in
open P2EnhancedTwentyOneTrimError (cleanCount) in
/-- D7 and D8 occur in Gamma7 and Gamma8 with the actual smaller prime
as their moving cutoff. Separating any admitted subfamily preserves the
cost of the entire complementary switched domain. -/
theorem manuscriptWSeed_gamma78_split {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 2) (F : Finset (Fin (N + 1) × Fin (N + 1)))
    (hF : F ⊆ pairChildren 0 (Fin.natAdd 2 piece) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let b := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
    let i := 7 + piece.val
    let A := manuscriptTuples (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)) i
    manuscriptGamma N b (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)) i =
      (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) +
        ∑ l ∈ A \ F.image (fun r => [r.1.val, r.2.val]),
          cleanCount N b (b * l.prod) (l.getD (l.length - 2) 0) := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let cut := P2EnhancedTwentyOneSameQWeighted.cutoff Q b
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  let i := 7 + piece.val
  let A := manuscriptTuples z₀ z₁ z₂ z₃ z₄ i
  let toWord : (Fin (N + 1) × Fin (N + 1)) ↪ List ℕ :=
    ⟨fun r => [r.1.val, r.2.val], fun p r h => by
      have h₁ : p.1.val = r.1.val := congrArg (fun l : List ℕ => l.getD 0 0) h
      have h₂ : p.2.val = r.2.val := congrArg (fun l : List ℕ => l.getD 1 0) h
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)⟩
  have hmap : F.map toWord = F.image (fun r => [r.1.val, r.2.val]) := by
    rw [Finset.map_eq_image]
    rfl
  have hsub : F.map toWord ⊆ A := by
    intro l hl
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hl
    exact manuscriptWSeed_gamma78_child_word hN ht hq piece (hF hr)
  let f (l : List ℕ) := cleanCount N b (b * l.prod) (l.getD (l.length - 2) 0)
  change manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ i =
    (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) +
      ∑ l ∈ A \ F.image (fun r => [r.1.val, r.2.val]), f l
  calc
    _ = ∑ l ∈ A, f l := rfl
    _ = (∑ l ∈ A \ F.map toWord, f l) + ∑ l ∈ F.map toWord, f l := (Finset.sum_sdiff hsub).symm
    _ = _ := by
      rw [Finset.sum_map, hmap, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      change cleanCount N b (b * [r.1.val, r.2.val].prod)
        (([r.1.val, r.2.val].getD ([r.1.val, r.2.val].length - 2) 0 : ℕ) : ℝ) = _
      simp [mul_assoc]

/-- Each selected outer singleton lies in the original native window
at the actual prefix and is coprime to that prefix and the target. -/
theorem manuscriptWSeed_gamma234_child_window {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) {r : Fin (N + 1)}
    (hr : r ∈ singleChildren (.w2 0 piece) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let B := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) B
    r.val ∈ primeWindow (B * N) (cut (227 / 50))
      (cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)) := by
  intro B cut
  let z := cut (227 / 50)
  let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)
  have hm := mem_singleChildren.mp hr
  have hcoords (s : ℝ) := seed_relativePrime_cutoff_iff hN ht hq hm.1.1.pos s
  have hd := hm.2.2.1
  change relativePrime (manuscriptPrimeLevel N t) [t.2, t.1, q] r.val ∈
    P5OriginalActionMassBound.W2SingletonDomain parameters piece at hd
  have hlo : z < (r.val : ℝ) := by
    apply (hcoords (227 / 50)).1.mpr
    fin_cases piece <;> exact hd.1
  have hhi : (r.val : ℝ) < u := by
    fin_cases piece
    · exact (hcoords (11 / 5)).2.mpr hd.2
    · exact (hcoords (29 / 10)).2.mpr hd.2
    · exact (hcoords (61 / 25)).2.mpr hd.2
  have hprod : parentProduct [t.2, t.1, q] = B := by simp [B, parentProduct]; ac_rfl
  have hcop := hm.1.2
  rw [hprod, mul_comm N B] at hcop
  exact mem_primeWindow.mpr ⟨hm.1.1, hcop, hlo.le, hhi⟩

open P2EnhancedTwentyOneManuscript (manuscriptSingle) in
open P2EnhancedTwentyOneTrimError (cleanCount) in
/-- The three actual W2 singleton carriers lie in their original
negative occurrences. Each split preserves the cost of the complement
and the fixed comparison cutoff of the remaining cofactor. -/
theorem manuscriptWSeed_gamma234_split {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) (F : Finset (Fin (N + 1)))
    (hF : F ⊆ singleChildren (.w2 0 piece) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)) :
    let b := t.1 * t.2 * q
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
    let z := cut (227 / 50)
    let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)
    manuscriptSingle N b z u = (∑ r ∈ F, cleanCount N b (b * r.val) z) +
      ∑ p ∈ primeWindow 1 z u \ F.map Fin.valEmbedding, cleanCount N b (b * p) z := by
  let b := t.1 * t.2 * q
  let cut := P2EnhancedTwentyOneSameQWeighted.cutoff (manuscriptPrimeLevel N t) b
  let z := cut (227 / 50)
  let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)
  have hsub : F.map Fin.valEmbedding ⊆ primeWindow 1 z u := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hp, _, hlo, hhi⟩ := mem_primeWindow.mp (manuscriptWSeed_gamma234_child_window hN ht hq piece (hF hr))
    exact mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hlo, hhi⟩
  let f (p : ℕ) := cleanCount N b (b * p) z
  change (∑ p ∈ primeWindow 1 z u, f p) =
    (∑ r ∈ F, f r.val) + ∑ p ∈ primeWindow 1 z u \ F.map Fin.valEmbedding, f p
  rw [← Finset.sum_sdiff hsub, Finset.sum_map, add_comm]
  rfl

open P2EnhancedTwentyOneTrimError (cleanCarrier cleanCount) in
open P2EnhancedLiteralSieveError (literalCarrier) in
private theorem cleanCount_buchstab (N b D : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    cleanCount N b D z = cleanCount N b D w +
      ∑ p ∈ primeWindow 1 z w, cleanCount N b (D * p) (p : ℝ) := by
  have h := finite_buchstab (cleanCarrier N b D z) (fun p => (N - p) / D) (primeWindow 1 z w)
  have hkeep : siftedIndices (cleanCarrier N b D z) (fun p => (N - p) / D) (primeWindow 1 z w) =
      cleanCarrier N b D w := by
    ext p
    have hp := Finset.ext_iff.mp (siftedIndices_sieveCarrier N D 1 hzw) p
    simp only [siftedIndices, Finset.mem_filter] at hp
    simp only [siftedIndices, cleanCarrier, literalCarrier, Finset.mem_filter]
    tauto
  have hmass : firstMass (cleanCarrier N b D z) (fun p => (N - p) / D) (primeWindow 1 z w) =
      ∑ p ∈ primeWindow 1 z w, ((cleanCarrier N b (D * p) (p : ℝ)).card : ℤ) := by
    unfold firstMass
    apply Finset.sum_congr rfl
    intro q hq
    congr 2
    ext p
    have hp := Finset.ext_iff.mp (firstCarrier_eq N D 1 hq) p
    simp only [Finset.mem_filter] at hp
    simp only [cleanCarrier, literalCarrier, Finset.mem_filter]
    tauto
  rw [hkeep, hmass] at h
  have hsum : ((cleanCarrier N b D z).card : ℤ) = ((cleanCarrier N b D w).card : ℤ) +
      ∑ p ∈ primeWindow 1 z w, ((cleanCarrier N b (D * p) (p : ℝ)).card : ℤ) := by
    linarith only [h]
  unfold cleanCount
  exact_mod_cast hsum

open P2EnhancedTwentyOneTrimError (cleanCount) in
/-- Shared exact Buchstab identity for the original cleaned count, with the
cleaning divisor unchanged. The four-prefix feedback uses the same identity. -/
theorem cleanCount_buchstab_of_le (N b D : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    cleanCount N b D z = cleanCount N b D w +
      ∑ p ∈ primeWindow 1 z w, cleanCount N b (D * p) (p : ℝ) :=
  cleanCount_buchstab N b D hzw

open P2EnhancedTwentyOneTrimError (cleanCount) in
open P2EnhancedSeedSingletonPrimitive (profile s0) in
/-- The supported singleton has the original fixed W2 cutoff. Its
Buchstab correction starts at argument 11/5 and ends at the actual
upper endpoint of the window. All counts keep the same cleaning divisor. -/
theorem manuscriptWSeed_singleton_buchstab {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) {r : Fin (N + 1)}
    (hr : r ∈ singleChildren (.w2 0 piece) N (manuscriptPrimeLevel N t) [t.2, t.1, q]
      (physicalPrime N q))
    (hsupport : profile (relativePrime (manuscriptPrimeLevel N t) [t.2, t.1, q] r.val) ≤ 16 / 5) :
    let b := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let z := P2EnhancedTwentyOneSameQWeighted.cutoff Q b (227 / 50)
    let w := P2EnhancedTwentyOneSameQWeighted.cutoff Q (b * r.val) (16 / 5)
    (cleanCount N b (b * r.val) w = cleanCount N b (b * r.val) z +
      ∑ p ∈ primeWindow 1 w z, cleanCount N b (b * r.val * p) (p : ℝ)) ∧
    ∀ p ∈ primeWindow 1 w z,
      profile (relativePrime Q [t.2, t.1, q] r.val) - 1 <
        buchstabArgument Q (singleWord [t.2, t.1, q] r.val) p ∧
      buchstabArgument Q (singleWord [t.2, t.1, q] r.val) p ≤ 11 / 5 := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let R := Q / (b : ℝ)
  let z := P2EnhancedTwentyOneSameQWeighted.cutoff Q b (227 / 50)
  let w := P2EnhancedTwentyOneSameQWeighted.cutoff Q (b * r.val) (16 / 5)
  let u := relativePrime Q [t.2, t.1, q] r.val
  have hR : 1 < R := (seed_child_cutoff_le hN ht hq).1
  have hRp := zero_lt_one.trans hR
  have hrp : (0 : ℝ) < r.val := Nat.cast_pos.mpr (mem_singleChildren.mp hr).1.1.pos
  have hlevel : residualLevel Q [t.2, t.1, q] = R := by
    simp only [R, b, residualLevel, parentProduct, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc, mul_left_comm]
  have hlogz : Real.log z = Real.log R / (227 / 50) := by
    unfold z P2EnhancedTwentyOneSameQWeighted.cutoff
    rw [Real.log_rpow hRp]
    ring
  have hratio : Real.log (R / (r.val : ℝ)) = profile u * Real.log z := by
    unfold u relativePrime
    rw [hlevel, hlogz, Real.log_div hRp.ne' hrp.ne']
    unfold profile s0
    field_simp [(Real.log_pos hR).ne']
  have hw : w = (R / (r.val : ℝ)) ^ (1 / (16 / 5 : ℝ)) := by
    unfold w P2EnhancedTwentyOneSameQWeighted.cutoff R
    rw [Nat.cast_mul, div_div]
  have hw0 := div_pos hRp hrp
  have hz0 : 0 < z := Real.rpow_pos_of_pos hRp _
  have hzlog : 0 < Real.log z := by
    rw [hlogz]
    exact div_pos (Real.log_pos hR) (by norm_num)
  have hcut : w ≤ z := by
    rw [hw]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hw0 _) hz0).mp
    rw [Real.log_rpow hw0, hratio]
    have hb := mul_le_mul_of_nonneg_right hsupport hzlog.le
    linarith only [hb]
  refine ⟨cleanCount_buchstab N b (b * r.val) hcut, ?_⟩
  intro p hp
  have hchildLevel : residualLevel Q (singleWord [t.2, t.1, q] r.val) = R / (r.val : ℝ) := by
    rw [P2EnhancedLowerPrimeChildGeometry.single_residual_level, hlevel]
  have hD : 1 < R / (r.val : ℝ) := hchildLevel ▸ (single_actual_residual hr).1
  have hProfile : 0 < profile u := by
    have h := Real.log_pos hD
    rw [hratio] at h
    by_contra! hp
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hp hzlog.le)) h
  have hzPow : (R / (r.val : ℝ)) ^ (1 / profile u) = z := by
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos hw0 _) hz0
    rw [Real.log_rpow hw0, hratio]
    field_simp [hProfile.ne']
  obtain ⟨hpPrime, _, hpLo, hpHi⟩ := mem_primeWindow.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
  have hshift := buchstab_shifted_parameter hD hp1 hProfile (by norm_num : (0 : ℝ) < 16 / 5)
    (hw ▸ hpLo) (hzPow.symm ▸ hpHi)
  unfold buchstabArgument
  rw [hchildLevel]
  rw [Real.log_div hw0.ne' (zero_lt_one.trans hp1).ne'] at hshift
  exact ⟨hshift.1, hshift.2.trans_eq (by norm_num)⟩

open P2EnhancedTwentyOneManuscript (manuscriptSingle) in
open P2EnhancedTwentyOneTrimError (cleanCount) in
open P2EnhancedSeedSingletonPrimitive (profile) in
/-- Substituting the supported singleton expansions into the original
negative Gamma occurrences keeps the complementary cost negative and
the nested child counts positive. -/
theorem manuscriptWSeed_gamma234_buchstab {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) (F : Finset (Fin (N + 1)))
    (hF : F ⊆ singleChildren (.w2 0 piece) N
      (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q))
    (hsupport : ∀ r ∈ F, profile (relativePrime (manuscriptPrimeLevel N t) [t.2, t.1, q] r.val) ≤ 16 / 5) :
    let b := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let cut := P2EnhancedTwentyOneSameQWeighted.cutoff Q b
    let z := cut (227 / 50)
    let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)
    let w (r : Fin (N + 1)) := P2EnhancedTwentyOneSameQWeighted.cutoff Q (b * r.val) (16 / 5)
    (-manuscriptSingle N b z u) =
      -(∑ r ∈ F, cleanCount N b (b * r.val) (w r)) +
        (∑ r ∈ F, ∑ p ∈ primeWindow 1 (w r) z, cleanCount N b (b * r.val * p) (p : ℝ)) -
        ∑ p ∈ primeWindow 1 z u \ F.map Fin.valEmbedding, cleanCount N b (b * p) z := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let cut := P2EnhancedTwentyOneSameQWeighted.cutoff Q b
  let z := cut (227 / 50)
  let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) piece)
  let w (r : Fin (N + 1)) := P2EnhancedTwentyOneSameQWeighted.cutoff Q (b * r.val) (16 / 5)
  have hsplit := manuscriptWSeed_gamma234_split hN ht hq piece F hF
  have hsum : (∑ r ∈ F, cleanCount N b (b * r.val) (w r)) =
      (∑ r ∈ F, cleanCount N b (b * r.val) z) +
        ∑ r ∈ F, ∑ p ∈ primeWindow 1 (w r) z, cleanCount N b (b * r.val * p) (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr =>
      (manuscriptWSeed_singleton_buchstab hN ht hq piece (hF hr) (hsupport r hr)).1
  change manuscriptSingle N b z u = (∑ r ∈ F, cleanCount N b (b * r.val) z) +
    ∑ p ∈ primeWindow 1 z u \ F.map Fin.valEmbedding, cleanCount N b (b * p) z at hsplit
  change -manuscriptSingle N b z u = _
  linarith only [hsplit, hsum]

open P2EnhancedTwentyOneSameQWeighted (Theta) in
open P2EnhancedLiteralSieveError (exceptionalOutputs exceptionalOutputs_card_le literalCount) in
open MathlibNt.SieveTheory.SingularSeries (liuUniversalProduct liuUniversalProduct_pos) in
private theorem eventually_manuscriptWSeedTwentyOne_upper (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      5 * (sourceSieveCount N b (b * N) (q : ℝ) : ℝ) ≤
        manuscriptWSeedTwentyOne N t q +
          epsilon * Theta N (manuscriptPrimeLevel N t) {b} (fun _ => 1) := by
  let eta : ℝ := a / (227 / 50)
  let C := 5 * (1 / eta + 1 / Real.log 2)
  have heta : 0 < eta := by norm_num [eta, a]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T₁, hT₁, hman⟩ := P2EnhancedTwentyOneManuscript.twentyOne_manuscript_comparison_on_labels
    (ι := Unit) heta (half_pos hepsilon)
  obtain ⟨T₂, hT₂, hpay⟩ := P2EnhancedCollisionThetaPayment.power_log_error_budget 1
    (C := C) (α := eta) (ε := epsilon * liuUniversalProduct)
    (by dsimp [C]; positivity) heta (mul_pos hepsilon liuUniversalProduct_pos)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop T₂,
    hlogTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hN₁ hN₂ hlog
  intro hEven E t ht q hq
  have hN4 : 4 ≤ N := hT₁.trans hN₁
  have hN1 : 1 < N := by omega
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let z := P2EnhancedTwentyOneSameQWeighted.cutoff Q b
  obtain ⟨hb, hR, hQN, hprime, hcut, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hbr : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbN : b ≤ N := by
    have h := (lt_div_iff₀ hbr).mp hR
    exact_mod_cast ((by simpa only [one_mul] using h.le : (b : ℝ) ≤ Q).trans hQN)
  have hzR : z (227 / 50) ≤ Q / b := by
    exact Real.rpow_le_self_of_one_le hR.le (by norm_num : (1 / (227 / 50 : ℝ)) ≤ 1)
  have hsize : (b : ℝ) * (N : ℝ) ^ eta ≤ N := by
    rw [mul_comm]
    exact ((le_div_iff₀ hbr).mp (hcut.trans hzR)).trans hQN
  let theta := Theta N Q {b} (fun _ => 1)
  have h21 : 5 * literalCount N b (z (11 / 5)) ≤
      manuscriptWSeedTwentyOne N t q + (epsilon / 2) * theta := by
    have h := hman N hN₁ hEven Q {()} (fun _ => b) (fun _ => 1)
      (11 / 5) (227 / 50) (353 / 100) (29 / 10) (61 / 25) hQN
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => hb) (fun _ _ => zero_le_one) (fun _ _ => hR)
      (fun _ _ => hprime) (fun _ _ => hcut)
    simpa only [Finset.sum_singleton, one_mul, manuscriptWSeedTwentyOne, theta, Theta] using h
  have hmask := (abs_le.mp (P2EnhancedLiteralTwentyOneTerms.literal_base_difference
    (eta := eta) (z := z (11 / 5)) hN4 hEven hb heta)).2
  have hdiff : (sourceSieveCount N b (b * N) (q : ℝ) : ℝ) - literalCount N b (z (11 / 5)) ≤
      (exceptionalOutputs N b).card := by
    have hz := (seed_child_cutoff_le hN1 ht hq).2
    exact (sub_le_sub_right (Int.cast_le.mpr (sourceSieveCount_antitone N b (b * N) hz)) _).trans hmask
  have hlinear : 1 / eta + Real.log N / Real.log 2 ≤ (1 / eta + 1 / Real.log 2) * Real.log N := by
    have h := le_mul_of_one_le_right (div_nonneg zero_le_one heta.le) hlog
    calc
      _ ≤ (1 / eta) * Real.log N + Real.log N / Real.log 2 := by linarith only [h]
      _ = _ := by ring
  have hcount : 5 * ((exceptionalOutputs N b).card : ℝ) ≤
      C * N * Real.log N / (N : ℝ) ^ eta * (1 / (b : ℝ)) := by
    calc
      _ ≤ 5 * ((1 / eta + Real.log N / Real.log 2) * (N : ℝ) / ((b : ℝ) * (N : ℝ) ^ eta)) :=
        mul_le_mul_of_nonneg_left (exceptionalOutputs_card_le hN1 hb hbN heta hprime hsize) (by norm_num)
      _ ≤ 5 * (((1 / eta + 1 / Real.log 2) * Real.log N) * (N : ℝ) /
          ((b : ℝ) * (N : ℝ) ^ eta)) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlinear (Nat.cast_nonneg N)) (by positivity)) (by norm_num)
      _ = _ := by simp only [C, div_eq_mul_inv, mul_inv_rev, one_mul]; ring
  have htheta := P2EnhancedThetaReciprocalMass.Theta_lower hN4 Q {b} (fun _ => 1)
    (fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hb)
    (fun _ _ => zero_le_one)
    (fun j hj => (Finset.mem_singleton.mp hj).symm ▸
      ⟨hR, P2EnhancedCollisionThetaPayment.residual_level_le_N hb hQN⟩)
  change _ ≤ theta at htheta
  simp only [Finset.sum_singleton] at htheta
  have hpayN := mul_le_mul_of_nonneg_right (hpay N hN₂)
    (div_nonneg zero_le_one hbr.le)
  rw [pow_one] at hpayN
  have hpaid : 5 * ((exceptionalOutputs N b).card : ℝ) ≤ (epsilon / 2) * theta := by
    refine (hcount.trans hpayN).trans ?_
    convert mul_le_mul_of_nonneg_left htheta (half_pos hepsilon).le using 1
    ring
  change 5 * (sourceSieveCount N b (b * N) (q : ℝ) : ℝ) ≤
    manuscriptWSeedTwentyOne N t q + epsilon * theta
  linarith only [hdiff, h21, hpaid]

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

/-- The finite sixth-row seed estimate uses the literal twenty-one
manuscript occurrences, on the same physical prefixes and row levels.
Only the original relative Theta allowance and the centre reserve remain. -/
theorem eventually_manuscriptRows_lower_of_clean_seed (epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E,
        let b := t.1 * t.2
        (sourceSieveCount N b (b * N) (manuscriptSeedParentCutoff N t) : ℝ) -
          (∑ q ∈ manuscriptWSeedPrimes N t,
            (manuscriptWSeedTwentyOne N t q + epsilon * P2EnhancedTwentyOneSameQWeighted.Theta
              N (manuscriptPrimeLevel N t) {b * q} (fun _ => 1))) / 5) -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_seed_centre_paid delta hdelta,
    eventually_manuscriptWSeedTwentyOne_upper epsilon heps] with N hN hcentre hseed
  intro hEven E
  have hmain := manuscriptRows_lower_of_seed_bound hN hEven E
    (fun t q => manuscriptWSeedTwentyOne N t q + epsilon * P2EnhancedTwentyOneSameQWeighted.Theta
      N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) (hseed hEven E)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hmain ⊢
  linarith only [hmain, hcentre E]

end

end ImbalancedChen.P5U6CausalLevelGeometry
