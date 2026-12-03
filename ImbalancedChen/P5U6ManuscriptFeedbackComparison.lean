import ImbalancedChen.P5U6ManuscriptSeedCount

/-! The original W2 feedback counts admit the twenty-one-term comparison
at the two-prime extensions of the actual sixth-row short seed. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Wu2008DoubleSieve
open scoped Classical Topology
open P2EnhancedLowerPrimeChildCarriers
open P2EnhancedLowerPrimeChildGeometry (single_actual_residual pair_actual_residual
  relativePrime_physical)
open P2EnhancedSeedSingletonPrimitive (parameters parameters_geometry profile)
open P2EnhancedTwentyOneTrimError (cleanCount cleanCount_le_literalCount)
open P2EnhancedLiteralSieveError (literalCount literalCarrier mem_literalCarrier_iff)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneManuscript (manuscriptLocal twentyOne_manuscript_comparison_on_labels)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private theorem feedback_cutoff_power {N D : ℕ} {Q s : ℝ}
    (hN : 1 < N) (hR : 0 < Q / (D : ℝ)) (hs : 0 < s) :
    seedCutoff Q D s = (N : ℝ) ^ ((Real.log (Q / D) / Real.log (N : ℝ)) / s) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hR _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
  rw [Real.log_rpow hR, Real.log_rpow (zero_lt_one.trans hNr)]
  field_simp [(Real.log_pos hNr).ne', hs.ne']

private theorem feedback_prime_power {N r : ℕ} (hN : 1 < N) (hr : 0 < r) :
    (N : ℝ) ^ physicalPrime N r = (r : ℝ) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hr'
  rw [Real.log_rpow (zero_lt_one.trans hNr), physicalPrime,
    div_mul_cancel₀ _ (Real.log_pos hNr).ne']

/-- The next seed comparison at the same total level and enlarged prefix. -/
def manuscriptWSeedChildTwentyOne (N D : ℕ) (Q : ℝ) : ℝ :=
  manuscriptLocal N D (seedCutoff Q D (227 / 50)) (seedCutoff Q D (353 / 100))
    (seedCutoff Q D (29 / 10)) (seedCutoff Q D (61 / 25)) (seedCutoff Q D (11 / 5))

theorem cleanCount_le_literalCount_of_cutoff_le {N B D : ℕ} {z y : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hy : y ≤ z) :
    cleanCount N B D z ≤ literalCount N D y := by
  refine (cleanCount_le_literalCount N B D z).trans ?_
  unfold literalCount
  exact_mod_cast (Finset.card_le_card (by
    intro p hp
    obtain ⟨hpn, hprime, hd, hf⟩ := (mem_literalCarrier_iff hN he).mp hp
    exact (mem_literalCarrier_iff hN he).mpr
      ⟨hpn, hprime, hd, fun q hq hqz => hf q hq (hqz.trans_le hy)⟩ :
    literalCarrier N D z ⊆ literalCarrier N D (y)))

private theorem eventually_feedback_comparison (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ (Even N → ∀ (B r s : ℕ) (Q z : ℝ),
      let D := B * r * s
      0 < B → r.Prime → s.Prime → Q ≤ (N : ℝ) →
      (∀ p ∈ B.primeFactors, (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ)) →
      (a / 5 : ℝ) ≤ Real.log (Q / (D : ℝ)) / Real.log (N : ℝ) →
      1 < Q / (D : ℝ) →
      seedCutoff Q D (11 / 5) ≤ z →
      seedCutoff Q D (11 / 5) ≤ (r : ℝ) → seedCutoff Q D (11 / 5) ≤ (s : ℝ) →
      5 * cleanCount N B D z ≤
        manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)) := by
  let eta : ℝ := a / (5 * (227 / 50))
  obtain ⟨T, hT, hcmp⟩ := twentyOne_manuscript_comparison_on_labels
    (ι := Unit) (eta := eta) (by norm_num [eta, a]) hepsilon
  filter_upwards [eventually_ge_atTop T] with N hNT
  have hN : 1 < N := by omega
  refine ⟨hN, ?_⟩
  intro he B r s Q z
  dsimp only
  intro hB hr hs hQN hprev hsize hR hz hz₁ hz₂
  let D := B * r * s
  have hD : 0 < D := mul_pos (mul_pos hB hr.pos) hs.pos
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ eta ≤ seedCutoff Q D (227 / 50) := by
    rw [feedback_cutoff_power hN (zero_lt_one.trans hR) (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    dsimp only [eta]
    rw [show a / (5 * (227 / 50)) = a / 5 / (227 / 50) by ring]
    exact div_le_div_of_nonneg_right hsize (by norm_num : (0 : ℝ) ≤ 227 / 50)
  have hlo : (N : ℝ) ^ eta ≤ seedCutoff Q D (11 / 5) :=
    hpow.trans (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num))
  have hprimes (p : ℕ) (hp : p ∈ D.primeFactors) : (N : ℝ) ^ eta ≤ (p : ℝ) := by
    obtain ⟨hpp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hdiv with hd | hds
    · rcases hpp.dvd_mul.mp hd with hb | hdr
      · exact (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [eta, a])).trans
          (hprev p (Nat.mem_primeFactors.mpr ⟨hpp, hb, hB.ne'⟩))
      · rw [((Nat.dvd_prime hr).mp hdr).resolve_left hpp.ne_one]
        exact hlo.trans hz₁
    · rw [((Nat.dvd_prime hs).mp hds).resolve_left hpp.ne_one]
      exact hlo.trans hz₂
  have hcount := cleanCount_le_literalCount_of_cutoff_le (B := B) (D := D) (hT.trans hNT) he hz
  have hc := hcmp N hNT he Q {()} (fun _ => D) (fun _ => 1)
    (11 / 5) (227 / 50) (353 / 100) (29 / 10) (61 / 25) hQN
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => hD) (fun _ _ => zero_le_one) (fun _ _ => hR)
    (fun _ _ => hprimes) (fun _ _ => hpow)
  exact (mul_le_mul_of_nonneg_left hcount (by norm_num)).trans
    (by simpa only [Finset.sum_singleton, one_mul, manuscriptWSeedChildTwentyOne, Theta] using hc)

theorem manuscriptWSeed_pair_feedback_admitted
    {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 4) (r : Fin (N + 1) × Fin (N + 1)) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let old := [t.2, t.1, q]
    let D := B * r.1.val * r.2.val
    r ∈ pairChildren 0 piece N Q old (physicalPrime N q) →
    P5OriginalFeedbackDomains.pairProfile parameters piece (pairPoint Q old r.1.val r.2.val) ≤ 11 / 5 →
    (a / 5 : ℝ) ≤ Real.log (Q / (D : ℝ)) / Real.log (N : ℝ) ∧ 1 < Q / (D : ℝ) ∧
    seedCutoff Q D (11 / 5) ≤ (if piece.val < 2 then seedCutoff Q B (227 / 50) else (r.1.val : ℝ)) ∧
    seedCutoff Q D (11 / 5) ≤ (r.1.val : ℝ) ∧ seedCutoff Q D (11 / 5) ≤ (r.2.val : ℝ) := by
  dsimp only
  intro hr hshort
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let D := B * r.1.val * r.2.val
  let x := pairPoint Q old r.1.val r.2.val
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let R := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (pairWord old r.1.val r.2.val)
  let z := if piece.val < 2 then seedCutoff Q B (227 / 50) else (r.1.val : ℝ)
  change r ∈ pairChildren 0 piece N Q old (physicalPrime N q) at hr
  have hBprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hDprod : parentProduct (pairWord old r.1.val r.2.val) = D := by
    rw [parentProduct, (pairWord_history old r.1.val r.2.val).2.2, hBprod]
    dsimp only [D]
    ac_rfl
  have hU := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
  obtain ⟨hp, hw, hord, hx, _, _, _⟩ := mem_pairChildren.mp hr
  have hx' : x ∈ P5OriginalActionMassBound.W2PairDomain parameters piece := hx
  have hL : a < L := (manuscriptWSeed_feedback_level hN ht hq).2.1
  have hL0 : 0 < L := (by norm_num [a] : (0 : ℝ) < a).trans hL
  have hx₀ : L * x 0 = physicalPrime N r.1.val := relativePrime_physical hw
  have hx₁ : L * x 1 = physicalPrime N r.2.val := relativePrime_physical hw
  have hR : 1 < Q / (D : ℝ) := by
    simpa only [residualLevel, hDprod] using (pair_actual_residual hr).1
  have hRlog : R = Real.log (Q / D) / Real.log (N : ℝ) := by
    simp only [R, P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hDprod]
  have hRform : R = L * (1 - x 0 - x 1) := by
    dsimp only [R]
    rw [(pair_actual_residual hr).2.2, ← hx₀, ← hx₁]
    ring
  have hRmin : a / 5 ≤ R := by
    have hxsum := (P5OriginalFeedbackDomains.W2PairDomain_geometry parameters_geometry piece hx').2
    rw [hRform]
    nlinarith only [hL, mul_le_mul_of_nonneg_left hxsum hL0.le]
  have hseed : seedCutoff Q D (11 / 5) ≤ (r.1.val : ℝ) := by
    have hcut := (manuscriptWSeed_pair_sameQ hN ht hq piece hr hshort).2.2.1
    change R / (11 / 5) ≤ physicalPrime N r.1.val at hcut
    rw [feedback_cutoff_power hN (zero_lt_one.trans hR) (by norm_num), ← hRlog,
      ← feedback_prime_power hN hp.1.1.pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hcut
  have hz : seedCutoff Q D (11 / 5) ≤ z := by
    unfold z
    split_ifs with hfixed
    · have hfixedCut : R / (11 / 5) ≤ L / (227 / 50) := by
        change P5OriginalFeedbackDomains.pairProfile parameters piece x ≤ 11 / 5 at hshort
        rw [P5OriginalFeedbackDomains.pairProfile, if_pos hfixed] at hshort
        change (227 / 50 : ℝ) * (1 - x 0 - x 1) ≤ 11 / 5 at hshort
        rw [hRform]
        have hscaled := mul_le_mul_of_nonneg_left hshort hL0.le
        linarith only [hscaled, show (227 / 50 : ℝ) * (L * (1 - x 0 - x 1)) =
          L * ((227 / 50 : ℝ) * (1 - x 0 - x 1)) by ring]
      rw [feedback_cutoff_power hN (zero_lt_one.trans hR) (by norm_num),
        feedback_cutoff_power hN (zero_lt_one.trans hU) (by norm_num), ← hRlog]
      have hLlog : L = Real.log (Q / B) / Real.log (N : ℝ) := by
        simp only [L, P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hBprod]
      rw [← hLlog]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hfixedCut
    · exact hseed
  exact ⟨hRlog ▸ hRmin, hR, hz, hseed, hseed.trans (by exact_mod_cast hord.le)⟩

/-- Uniform finite comparison for the four supported original pair windows.
The first two use the fixed original cutoff and the last two the smaller
prime. The same Q and the actual five-prime modulus enter the next seed. -/
theorem eventually_manuscriptWSeed_pair_feedback_comparison
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      ∀ (piece : Fin 4) (r : Fin (N + 1) × Fin (N + 1)),
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let old := [t.2, t.1, q]
      let D := B * r.1.val * r.2.val
      r ∈ pairChildren 0 piece N Q old (physicalPrime N q) →
      P5OriginalFeedbackDomains.pairProfile parameters piece (pairPoint Q old r.1.val r.2.val) ≤ 11 / 5 →
      5 * cleanCount N B D (if piece.val < 2 then seedCutoff Q B (227 / 50) else (r.1.val : ℝ)) ≤
        manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1) := by
  filter_upwards [eventually_feedback_comparison epsilon hepsilon] with N hNcmp
  obtain ⟨hN, hcmp⟩ := hNcmp
  intro he E t ht q hq piece r
  dsimp only
  intro hr hshort
  obtain ⟨hRmin, hR, hz, hz₁, hz₂⟩ := manuscriptWSeed_pair_feedback_admitted hN ht hq piece r hr hshort
  obtain ⟨hB, _, hQN, hprev, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hm := mem_pairChildren.mp hr
  exact hcmp he _ _ _ _ _ hB hm.1.1.1 hm.1.2.1 hQN hprev hRmin hR hz hz₁ hz₂

theorem manuscriptWSeed_singleton_feedback_admitted
    {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (piece : Fin 3) (r s : Fin (N + 1)) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let old := [t.2, t.1, q]
    let parent := singleWord old r.val
    let D := B * r.val * s.val
    r ∈ singleChildren (.w2 0 piece) N Q old (physicalPrime N q) →
    s ∈ singleChildren (.buchstab false (profile (relativePrime Q old r.val)))
      N Q parent (physicalPrime N r.val) →
    buchstabArgument Q parent s.val ≤ 11 / 5 →
    (a / 5 : ℝ) ≤ Real.log (Q / (D : ℝ)) / Real.log (N : ℝ) ∧ 1 < Q / (D : ℝ) ∧
    seedCutoff Q D (11 / 5) ≤ (s.val : ℝ) ∧ seedCutoff Q D (11 / 5) ≤ (r.val : ℝ) := by
  dsimp only
  intro hr hs hshort
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  let parent := singleWord old r.val
  let D := B * r.val * s.val
  let u := relativePrime Q old r.val
  let w := buchstabArgument Q parent s.val
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
  let R := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q (singleWord parent s.val)
  change r ∈ singleChildren (.w2 0 piece) N Q old (physicalPrime N q) at hr
  change s ∈ singleChildren (.buchstab false (profile u)) N Q parent (physicalPrime N r.val) at hs
  have hBprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hDprod : parentProduct (singleWord parent s.val) = D := by
    rw [parentProduct, (singleWord_history parent s.val).2.2]
    change parentProduct (singleWord old r.val) * s.val = D
    rw [parentProduct, (singleWord_history old r.val).2.2, hBprod]
  have hr' := mem_singleChildren.mp hr
  have hs' := mem_singleChildren.mp hs
  have hu : u ∈ P5OriginalActionMassBound.W2SingletonDomain parameters piece := hr'.2.2.1
  rw [P2EnhancedSeedSingletonPrimitive.original_singleton_domain] at hu
  have huHi := hu.2.trans_le (P2EnhancedSeedSingletonPrimitive.literal_bounds piece).2.2.2.1
  have hwLo : profile u - 1 ≤ w := hs'.2.2.1.2.1
  have hw : 1 ≤ w := by
    have h := P2EnhancedSeedSingletonPrimitive.profile_gt_two huHi.le
    linarith only [hwLo, h]
  have hL : a < L := (manuscriptWSeed_feedback_level hN ht hq).2.1
  have hL0 : 0 < L := (by norm_num [a] : (0 : ℝ) < a).trans hL
  have hRform : R = L * (1 - u) * w / (w + 1) :=
    (nested_buchstab_physical_exponents hr hs hw).2.2
  have hRmin : a / 5 ≤ R := by
    have hLpart : 0 ≤ L * (1 - u) := mul_nonneg hL0.le (by linarith only [huHi])
    have hhalf : L * (1 - u) / 2 ≤ R := by
      rw [hRform]
      apply (le_div_iff₀ (by linarith only [hw] : 0 < w + 1)).mpr
      nlinarith only [mul_nonneg hLpart (sub_nonneg.mpr hw)]
    have hbound := mul_le_mul_of_nonneg_left huHi.le hL0.le
    nlinarith only [hhalf, hbound, hL, hL0]
  have hR : 1 < Q / (D : ℝ) := by
    simpa only [residualLevel, hDprod] using (single_actual_residual hs).1
  have hRlog : R = Real.log (Q / D) / Real.log (N : ℝ) := by
    simp only [R, P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hDprod]
  have hcut := (manuscriptWSeed_singleton_nested_sameQ hN ht hq piece hr hs hshort).2.2.1
  have hseed : seedCutoff Q D (11 / 5) ≤ (s.val : ℝ) := by
    change R / (11 / 5) ≤ physicalPrime N s.val at hcut
    rw [feedback_cutoff_power hN (zero_lt_one.trans hR) (by norm_num), ← hRlog,
      ← feedback_prime_power hN hs'.1.1.pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hcut
  have horder : (s.val : ℝ) ≤ r.val := by
    rw [← feedback_prime_power hN hs'.1.1.pos, ← feedback_prime_power hN hr'.1.1.pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hs'.2.2.2.1.le
  exact ⟨hRlog ▸ hRmin, hR, hseed, hseed.trans horder⟩

/-- Uniform finite comparison for the nested Buchstab counts from the
three negative singleton occurrences. The actual cutoff is the last prime. -/
theorem eventually_manuscriptWSeed_singleton_feedback_comparison
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      ∀ (piece : Fin 3) (r s : Fin (N + 1)),
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let old := [t.2, t.1, q]
      let parent := singleWord old r.val
      let D := B * r.val * s.val
      r ∈ singleChildren (.w2 0 piece) N Q old (physicalPrime N q) →
      s ∈ singleChildren (.buchstab false (profile (relativePrime Q old r.val)))
        N Q parent (physicalPrime N r.val) →
      buchstabArgument Q parent s.val ≤ 11 / 5 →
      5 * cleanCount N B D (s.val : ℝ) ≤
        manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1) := by
  filter_upwards [eventually_feedback_comparison epsilon hepsilon] with N hNcmp
  obtain ⟨hN, hcmp⟩ := hNcmp
  intro he E t ht q hq piece r s
  dsimp only
  intro hr hs hshort
  obtain ⟨hRmin, hR, hseed, hz₁⟩ := manuscriptWSeed_singleton_feedback_admitted hN ht hq piece r s hr hs hshort
  obtain ⟨hB, _, hQN, hprev, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  exact hcmp he _ _ _ _ _ hB (mem_singleChildren.mp hr).1.1 (mem_singleChildren.mp hs).1.1
    hQN hprev hRmin hR hseed hz₁ hseed

end

end ImbalancedChen.P5U6CausalLevelGeometry
