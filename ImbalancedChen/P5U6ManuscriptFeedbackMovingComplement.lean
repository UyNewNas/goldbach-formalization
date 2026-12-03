import ImbalancedChen.P5U6ManuscriptFeedbackCounts
import ImbalancedChen.P5U6ManuscriptMovingPairs

/-! The exact retained moving-pair costs after the D7 and D8 feedback
children have been extracted. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset Wu2008DoubleSieve
open scoped Classical BigOperators Topology
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private def movingFeedbackWord (N : ℕ) : (Fin (N + 1) × Fin (N + 1)) ↪ List ℕ :=
  ⟨fun r => [r.1.val, r.2.val], fun p r h => by
    have h₁ : p.1.val = r.1.val := congrArg (fun l : List ℕ => l.getD 0 0) h
    have h₂ : p.2.val = r.2.val := congrArg (fun l : List ℕ => l.getD 1 0) h
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)⟩

/-- The original moving Gamma7/Gamma8 words after removal of the
supported D7/D8 child words in their original increasing order. -/
def manuscriptWSeedMovingFeedbackComplement (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) :
    Finset (List ℕ) :=
  manuscriptWSeedSwitchTuples N t q (7 + j.val) \
    (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)).map (movingFeedbackWord N)

theorem manuscriptWSeed_moving_feedback_remainder_eq (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) :
    manuscriptWSeedMovingFeedbackRemainder N t q j =
      ∑ l ∈ manuscriptWSeedMovingFeedbackComplement N t q j,
        let B := t.1 * t.2 * q
        cleanCount N B (B * l.prod) (l.getD (l.length - 2) 0 : ℝ) := by
  unfold manuscriptWSeedMovingFeedbackRemainder manuscriptWSeedMovingFeedbackComplement
  rw [Finset.map_eq_image]
  rfl

private theorem movingFeedback_subset {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 2) :
    (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)).map (movingFeedbackWord N) ⊆
      manuscriptWSeedSwitchTuples N t q (7 + j.val) := by
  intro l hl
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hl
  exact manuscriptWSeed_gamma78_child_word hN ht hq j (Finset.mem_filter.mp hr).1

private theorem movingFeedback_theta_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 2) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    (∑ l ∈ manuscriptWSeedMovingFeedbackComplement N t q j,
      manuscriptWSeedMovingPairThetaTerm N t q l) +
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
        Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
      ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
        manuscriptWSeedMovingPairThetaTerm N t q l := by
  intro B Q
  have hB : B.Coprime N :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨(manuscriptWSeed_prefix_prime_coprime hN ht hq 0).2,
        (manuscriptWSeed_prefix_prime_coprime hN ht hq 1).2⟩,
      (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).2⟩
  let F := manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)
  let S := F.map (movingFeedbackWord N)
  let f := manuscriptWSeedMovingPairThetaTerm N t q
  have hmap : (∑ l ∈ S, f l) = ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
    dsimp only [S]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (mem_manuscriptWSeedFeedbackPairs hN ht hq (Fin.natAdd 2 j) r).mp hr
    have hcop : (B * r.1.val * r.2.val).Coprime N := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨hB, (Nat.coprime_mul_iff_right.mp h.1.2).1⟩,
        (Nat.coprime_mul_iff_right.mp h.2.1.2).1⟩
    change f [r.1.val, r.2.val] = _
    have hprod : B * [r.1.val, r.2.val].prod = B * r.1.val * r.2.val := by simp [mul_assoc]
    change (if (B * [r.1.val, r.2.val].prod).Coprime N then
      Theta N Q {B * [r.1.val, r.2.val].prod} (fun _ => 1) else 0) = _
    rw [hprod, if_pos hcop]
  change (∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val) \ S, f l) +
    (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
    ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), f l
  rw [← hmap]
  exact Finset.sum_sdiff (movingFeedback_subset hN ht hq j)

/-- The signed long-modulus AP on the retained moving-pair prefixes,
using their original first-prime cutoff. -/
def manuscriptWSeedMovingFeedbackLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  manuscriptWSeedMovingPairSubfamilyAP manuscriptWSeedMovingFeedbackComplement N t q
    (fun m => panModulusCutoff N D < m)

/-- Upper cost of the actual retained Gamma7/Gamma8 counts. The
original two ordinary integrals are debited by the exact extracted
Theta masses, with only the retained long AP sum left. -/
theorem exists_manuscriptWSeed_moving_feedback_remainder_upper
    (epsilon eta delta : ℝ) (heps : 0 < epsilon) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ j : Fin 2, manuscriptWSeedMovingFeedbackRemainder N t q j) ≤
        (1 + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          let B := t.1 * t.2 * q
          let Q := manuscriptPrimeLevel N t
          ((∑ j : Fin 2, manuscriptWSeedMovingPairIntegral j) + eta) *
            Theta N Q {B} (fun _ => 1) -
            ∑ j : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
              Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedMovingFeedbackLong N D t q) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hbound⟩ := exists_manuscriptWSeedMovingPairSubfamily_upper
    manuscriptWSeedMovingFeedbackComplement (fun _ _ _ _ => Finset.sdiff_subset)
    epsilon delta heps hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, eventually_manuscriptWSeed_moving_pair_theta_le (eta / 2) (half_pos heta),
    eventually_gt_atTop (1 : ℕ)] with N hbound hmean hN
  intro he E
  let total (f : (ℕ × ℕ) → ℕ → ℝ) := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, f t q
  let th (t : ℕ × ℕ) (q : ℕ) :=
    ∑ j : Fin 2, ∑ l ∈ manuscriptWSeedMovingFeedbackComplement N t q j,
      manuscriptWSeedMovingPairThetaTerm N t q l
  let mass (t : ℕ × ℕ) (q : ℕ) :=
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    ∑ j : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
      Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)
  let main (t : ℕ × ℕ) (q : ℕ) :=
    ((∑ j : Fin 2, manuscriptWSeedMovingPairIntegral j) + eta) *
      Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) - mass t q
  have hth : total th ≤ total main := by
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    have hsplit : th t q + mass t q = ∑ j : Fin 2,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
          manuscriptWSeedMovingPairThetaTerm N t q l := by
      unfold th mass
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => movingFeedback_theta_split hN ht hq j)
    apply le_sub_iff_add_le.mpr
    rw [hsplit]
    have hm (j : Fin 2) :
        (∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
          manuscriptWSeedMovingPairThetaTerm N t q l) ≤
          (manuscriptWSeedMovingPairIntegral j + eta / 2) *
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) := hmean E t ht q hq j
    have h := add_le_add (hm 0) (hm 1)
    simp only [Fin.sum_univ_two]
    convert h using 1
    ring
  have hb := hbound he E
  simp_rw [manuscriptWSeed_moving_feedback_remainder_eq]
  change _ ≤ (1 + epsilon) * total main + total (manuscriptWSeedMovingFeedbackLong N D) +
    delta * singularNormalization N
  have hm := mul_le_mul_of_nonneg_left hth (by linarith only [heps] : 0 ≤ 1 + epsilon)
  exact hb.trans (add_le_add (add_le_add hm le_rfl) le_rfl)

/-- In the original Gamma7/Gamma8 count, an upper defect on the actual
selected children gives the corresponding credit on their exact mass.
The cost of the remaining prefixes uses the native moving sieve. -/
theorem exists_manuscriptWSeed_moving_pairs_with_feedback_upper
    (epsilon eta delta J : ℝ) (heps : 0 < epsilon) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let total (f : (ℕ × ℕ) → ℕ → ℝ) :=
        ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, f t q
      let mass (t : ℕ × ℕ) (q : ℕ) :=
        let B := t.1 * t.2 * q
        let Q := manuscriptPrimeLevel N t
        ∑ j : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
          Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)
      (total (fun t q =>
        let B := t.1 * t.2 * q
        ∑ j : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
          cleanCount N B (B * r.1.val * r.2.val) (r.1.val : ℝ)) ≤ (1 - J) * total mass) →
      total (fun t q =>
        let B := t.1 * t.2 * q
        let z := seedCutoff (manuscriptPrimeLevel N t) B
        ∑ j : Fin 2, manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
          (z (61 / 25)) (z (11 / 5)) (7 + j.val)) ≤
        (1 + epsilon) * ((∑ j : Fin 2, manuscriptWSeedMovingPairIntegral j) + eta) *
          total (fun t q => Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) -
        (J + epsilon) * total mass + total (manuscriptWSeedMovingFeedbackLong N D) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hbound⟩ := exists_manuscriptWSeed_moving_feedback_remainder_upper
    epsilon eta delta heps heta hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℕ)] with N hbound hN
  intro he E total mass hchild
  let parentMass := total (fun t q => Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1))
  let K := (∑ j : Fin 2, manuscriptWSeedMovingPairIntegral j) + eta
  let child := total (fun t q =>
    let B := t.1 * t.2 * q
    ∑ j : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j),
      cleanCount N B (B * r.1.val * r.2.val) (r.1.val : ℝ))
  let complement := total (fun t q => ∑ j : Fin 2, manuscriptWSeedMovingFeedbackRemainder N t q j)
  have hpart :
      total (fun t q =>
        let B := t.1 * t.2 * q
        let z := seedCutoff (manuscriptPrimeLevel N t) B
        ∑ j : Fin 2, manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
          (z (61 / 25)) (z (11 / 5)) (7 + j.val)) = child + complement := by
    dsimp only [child, complement, total]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j _
    exact manuscriptWSeed_gamma78_split hN ht hq j _ (Finset.filter_subset _ _)
  have hcomplement : complement ≤ (1 + epsilon) * (K * parentMass - total mass) +
      total (manuscriptWSeedMovingFeedbackLong N D) + delta * singularNormalization N := by
    simpa only [complement, K, parentMass, mass, total, Finset.sum_sub_distrib, Finset.mul_sum]
      using hbound he E
  change child ≤ (1 - J) * total mass at hchild
  change _ ≤ (1 + epsilon) * K * parentMass - (J + epsilon) * total mass +
    total (manuscriptWSeedMovingFeedbackLong N D) + delta * singularNormalization N
  rw [hpart]
  linarith only [hcomplement, hchild]

end

end ImbalancedChen.P5U6CausalLevelGeometry
