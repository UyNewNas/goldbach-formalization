import ImbalancedChen.P5U6ManuscriptFeedbackCounts

/-! The retained ordinary part of Gamma5 and Gamma6 after the original W2
feedback children have been extracted. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset Wu2008DoubleSieve
open scoped Classical BigOperators Topology
open P2EnhancedLowerPrimeChildCarriers (mem_pairChildren pairPoint parentProduct residualLevel relativePrime)
open P2EnhancedSeedSingletonPrimitive (parameters)
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedTwentyOneManuscript (manuscriptPair)
open P5CausalPrimeCorrectionPayment (cutoff)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private def ordinaryFeedbackPrimes (N : ℕ) : (Fin (N + 1) × Fin (N + 1)) ↪ (ℕ × ℕ) :=
  ⟨fun p => (p.1.val, p.2.val), fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩

/-- Exactly the ordinary pairs left after extracting the supported
feedback children from Gamma5 and Gamma6. -/
def manuscriptWSeedOrdinaryFeedbackComplement (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (i : Fin 2) :
    Finset (ℕ × ℕ) :=
  manuscriptWSeedOrdinaryPairs N t q i \
    (manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4))).map (ordinaryFeedbackPrimes N)

private theorem ordinaryFeedback_subset {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (i : Fin 2) :
    (manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4))).map (ordinaryFeedbackPrimes N) ⊆
      manuscriptWSeedOrdinaryPairs N t q i := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
  have hchild := (Finset.mem_filter.mp hr).1
  obtain ⟨hleft, hright, hord, hlo, hhi⟩ := manuscriptWSeed_gamma56_child_windows hN ht hq i hchild
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hleft, hright⟩, hord, hlo, hhi⟩
  · fin_cases i
    · right
      have hm := mem_pairChildren.mp hchild
      have hwall := hm.2.2.2.1.2.2.2
      have hU := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
      apply (manuscriptWSeed_pair_wall_iff (p := (r.1.val, r.2.val))
        hm.1.1.1.pos hm.1.2.1.pos hU).mpr
      have hprod : parentProduct [t.2, t.1, q] = t.1 * t.2 * q := by
        simp [parentProduct]
        ac_rfl
      change pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val 1 +
        2 * pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val 0 < 1 at hwall
      simpa only [pairPoint, relativePrime, residualLevel, hprod, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hwall
    · exact Or.inl rfl

/-- The literal remainder is the retained ordinary count and the original
corner count. The corner is independent of the supported feedback family. -/
theorem manuscriptWSeed_ordinary_feedback_remainder_eq {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (i : Fin 2) :
    let B := t.1 * t.2 * q
    let z := seedCutoff (manuscriptPrimeLevel N t) B (227 / 50)
    let C (p : ℕ × ℕ) := cleanCount N B (B * p.1 * p.2) z
    manuscriptWSeedOrdinaryFeedbackRemainder N t q i =
      (∑ p ∈ manuscriptWSeedOrdinaryFeedbackComplement N t q i, C p) +
        (∑ p ∈ manuscriptWSeedPairPrimes N t q i \ manuscriptWSeedOrdinaryPairs N t q i, C p) := by
  intro B z C
  let F := manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4))
  let S := F.map (ordinaryFeedbackPrimes N)
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i)
  let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i)
  let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)
  have h₁ := manuscriptWSeed_pair_terms_split N t q i
  change manuscriptPair N B z u v w =
    (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, C p) +
      ∑ p ∈ manuscriptWSeedPairPrimes N t q i \ manuscriptWSeedOrdinaryPairs N t q i, C p at h₁
  have h₂ := manuscriptWSeed_gamma56_split hN ht hq i F (Finset.filter_subset _ _)
  change manuscriptPair N B z u v w = (∑ r ∈ F, C (r.1.val, r.2.val)) +
    manuscriptWSeedOrdinaryFeedbackRemainder N t q i at h₂
  have hsub : S ⊆ manuscriptWSeedOrdinaryPairs N t q i := ordinaryFeedback_subset hN ht hq i
  have h₃ := Finset.sum_sdiff (f := C) hsub
  have h₄ : (∑ p ∈ S, C p) = ∑ r ∈ F, C (r.1.val, r.2.val) := by
    dsimp only [S]
    rw [Finset.sum_map]
    rfl
  change _ = (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i \ S, C p) + _
  linarith only [h₁, h₂, h₃, h₄]

private theorem ordinaryFeedback_theta_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    (∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryFeedbackComplement N t q i,
      manuscriptWSeedOrdinaryPairThetaTerm N t q p) +
      (∑ i : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4)),
        Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) = manuscriptWSeedCoprimePairTheta N t q := by
  intro B Q
  have hB : B.Coprime N :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨(manuscriptWSeed_prefix_prime_coprime hN ht hq 0).2,
        (manuscriptWSeed_prefix_prime_coprime hN ht hq 1).2⟩,
      (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).2⟩
  let f := manuscriptWSeedOrdinaryPairThetaTerm N t q
  unfold manuscriptWSeedCoprimePairTheta
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let F := manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4))
  let S := F.map (ordinaryFeedbackPrimes N)
  have hmap : (∑ p ∈ S, f p) = ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
    dsimp only [S]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (mem_manuscriptWSeedFeedbackPairs hN ht hq (i.castLE (by decide : 2 ≤ 4)) r).mp hr
    have hcop : (B * r.1.val * r.2.val).Coprime N := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨hB, (Nat.coprime_mul_iff_right.mp h.1.2).1⟩,
        (Nat.coprime_mul_iff_right.mp h.2.1.2).1⟩
    change f (r.1.val, r.2.val) = _
    change (if (B * r.1.val * r.2.val).Coprime N then
      Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) else 0) = _
    exact if_pos hcop
  change (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i \ S, f p) +
    (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
      ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, f p
  rw [← hmap]
  exact Finset.sum_sdiff (ordinaryFeedback_subset hN ht hq i)

/-- The remaining ordinary Gamma5/Gamma6 prefixes with their native
signed AP terms, above the actual classical short cutoff. -/
def manuscriptWSeedOrdinaryFeedbackLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryFeedbackComplement N t q i,
    let d := t.1 * t.2 * q * p.1 * p.2
    manuscriptNativePairAPPart N d (Nat.ceil (cutoff N))
      (manuscriptWSeedPairUpperCutoff N t q p)
      (manuscriptPrimeLevel N t / (d : ℝ)) (fun m => panModulusCutoff N D < m)

/-- Ordinary upper cost of the exact Gamma5/Gamma6 remainder. The
extracted feedback mass is debited from the ordinary main term. The
corner stays literal and the long sum is taken on the retained labels. -/
theorem exists_manuscriptWSeed_ordinary_feedback_remainder_upper
    (epsilon eta delta : ℝ) (heps : 0 < epsilon) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ i : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q i) ≤
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ i : Fin 2,
          ∑ p ∈ manuscriptWSeedPairPrimes N t q i \ manuscriptWSeedOrdinaryPairs N t q i,
            let B := t.1 * t.2 * q
            cleanCount N B (B * p.1 * p.2) (seedCutoff (manuscriptPrimeLevel N t) B (227 / 50))) +
        (1 + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          let B := t.1 * t.2 * q
          let Q := manuscriptPrimeLevel N t
          ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) + eta) *
            Theta N Q {B} (fun _ => 1) -
            ∑ i : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4)),
              Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedOrdinaryFeedbackLong N D t q) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hbound⟩ := exists_manuscriptWSeedOrdinaryPairSubfamily_upper
    manuscriptWSeedOrdinaryFeedbackComplement (fun _ _ _ _ => Finset.sdiff_subset)
    epsilon delta heps hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, eventually_manuscriptWSeedCoprimePairTheta_le eta heta,
    eventually_gt_atTop (1 : ℕ)] with N hbound hmean hN
  intro he E
  let total (f : (ℕ × ℕ) → ℕ → ℝ) := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, f t q
  let C (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) :=
    let B := t.1 * t.2 * q
    cleanCount N B (B * p.1 * p.2) (seedCutoff (manuscriptPrimeLevel N t) B (227 / 50))
  let corner (t : ℕ × ℕ) (q : ℕ) :=
    ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedPairPrimes N t q i \ manuscriptWSeedOrdinaryPairs N t q i, C t q p
  let complement (t : ℕ × ℕ) (q : ℕ) :=
    ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryFeedbackComplement N t q i, C t q p
  let th (t : ℕ × ℕ) (q : ℕ) :=
    ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryFeedbackComplement N t q i,
      manuscriptWSeedOrdinaryPairThetaTerm N t q p
  let mass (t : ℕ × ℕ) (q : ℕ) :=
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    ∑ i : Fin 2, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q (i.castLE (by decide : 2 ≤ 4)),
      Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)
  let main (t : ℕ × ℕ) (q : ℕ) :=
    ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) + eta) *
      Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) - mass t q
  have hth : total th ≤ total main := by
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    have hsplit : th t q + mass t q = manuscriptWSeedCoprimePairTheta N t q :=
      ordinaryFeedback_theta_split hN ht hq
    apply le_sub_iff_add_le.mpr
    rw [hsplit]
    exact hmean E t ht q hq
  have hcount : total (fun t q => ∑ i : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q i) =
      total complement + total corner := by
    unfold total complement corner
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    exact Finset.sum_congr rfl (fun i _ => manuscriptWSeed_ordinary_feedback_remainder_eq hN ht hq i)
  have hnative : total complement ≤ (1 + epsilon) * total th +
      total (manuscriptWSeedOrdinaryFeedbackLong N D) + delta * singularNormalization N := hbound he E
  change _ ≤ total corner + (1 + epsilon) * total main +
    total (manuscriptWSeedOrdinaryFeedbackLong N D) + delta * singularNormalization N
  change total (fun t q => ∑ i : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q i) ≤ _
  rw [hcount]
  have hm := mul_le_mul_of_nonneg_left hth (by linarith only [heps] : 0 ≤ 1 + epsilon)
  linarith only [hm, hnative]


end

end ImbalancedChen.P5U6CausalLevelGeometry
