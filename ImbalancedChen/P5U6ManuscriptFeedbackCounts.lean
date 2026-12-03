import ImbalancedChen.P5U6ManuscriptFeedbackMass

/-! Finite substitution of the seven actual feedback families in the
original W2 count. Every complementary occurrence keeps its cutoff. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset Wu2008DoubleSieve
open scoped Classical BigOperators Topology
open P2EnhancedLowerPrimeChildCarriers
open P2EnhancedSeedSingletonPrimitive (parameters profile a0 s0)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedTwentyOneManuscript (manuscriptSingle manuscriptPair manuscriptLocal)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma manuscriptSwitched manuscriptTuples)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private def singletonParents (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) :
    Finset (Fin (N + 1)) :=
  (manuscriptWSeedFeedbackSingles N t q j).image Prod.fst

private def singletonSeconds (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (r : Fin (N + 1)) :
    Finset ℕ :=
  ((manuscriptWSeedFeedbackSingles N t q j).filter (fun p => p.1 = r)).image (fun p => p.2.val)

private theorem singletonPairs_members {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {j : Fin 3}
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
    let Q := manuscriptPrimeLevel N t
    let old := [t.2, t.1, q]
    let parent := singleWord old r.1.val
    r.1 ∈ singleChildren (.w2 0 j) N Q old (physicalPrime N q) ∧
    r.2 ∈ singleChildren (.buchstab false (profile (relativePrime Q old r.1.val))) N Q
      parent (physicalPrime N r.1.val) ∧
    buchstabArgument Q parent r.2.val ≤ 11 / 5 := by
  rw [manuscriptWSeedFeedbackSingles, Finset.mem_map] at hr
  obtain ⟨⟨p, s⟩, hpair, rfl⟩ := hr
  obtain ⟨hp, hs⟩ := Finset.mem_sigma.mp hpair
  exact ⟨hp, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩

private theorem singletonPairs_window {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) {j : Fin 3}
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    profile (relativePrime Q [t.2, t.1, q] r.1.val) ≤ 16 / 5 ∧
      r.2.val ∈ primeWindow 1 (seedCutoff Q (B * r.1.val) (16 / 5))
        (seedCutoff Q B (227 / 50)) := by
  intro B Q
  let U := Q / (B : ℝ)
  let x := pairPointAt U (r.1.val, r.2.val)
  let u := x 0
  let v := x 1
  have hm := (mem_manuscriptWSeedFeedbackSingles hN ht hq j r).mp hr
  have hU : 1 < U := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hr₁ : (0 : ℝ) < r.1.val := Nat.cast_pos.mpr hm.1.1.pos
  have hr₂ : (0 : ℝ) < r.2.val := Nat.cast_pos.mpr hm.2.1.1.pos
  have hlo : (1 - u) / (16 / 5) ≤ v := hm.2.2.2.1
  have hhi : v < a0 := hm.2.2.2.2
  have hprofile : profile u ≤ 16 / 5 := by
    dsimp only [profile, s0]
    have hc := (div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo
    change v < (50 / 227 : ℝ) at hhi
    linarith only [hc, hhi]
  have hp : parentProduct [t.2, t.1, q] = B := by simp [B, parentProduct]; ac_rfl
  have hu : relativePrime Q [t.2, t.1, q] r.1.val = u := by
    simp only [relativePrime, residualLevel, hp, U, u, x, pairPointAt, Matrix.cons_val_zero]
  rw [hu]
  refine ⟨hprofile, mem_primeWindow.mpr ⟨hm.2.1.1, Nat.coprime_one_right _, ?_, ?_⟩⟩
  · change (Q / ((B * r.1.val : ℕ) : ℝ)) ^ (1 / (16 / 5 : ℝ)) ≤ (r.2.val : ℝ)
    rw [show Q / ((B * r.1.val : ℕ) : ℝ) = U / (r.1.val : ℝ) by
      simp only [U, Nat.cast_mul, div_div]]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hU0 hr₁) _) hr₂).mp
    rw [Real.log_rpow (div_pos hU0 hr₁), Real.log_div hU0.ne' hr₁.ne']
    have huLog : u * Real.log U = Real.log (r.1.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hvLog : v * Real.log U = Real.log (r.2.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hh := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo) hlogU.le
    nlinarith only [hh, huLog, hvLog]
  · change (r.2.val : ℝ) < U ^ (1 / (227 / 50 : ℝ))
    apply (Real.log_lt_log_iff hr₂ (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hU0]
    change Real.log (r.2.val : ℝ) / Real.log U < a0 at hhi
    have h := (div_lt_iff₀ hlogU).mp hhi
    simpa only [a0, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using h

private def singletonRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let z := seedCutoff Q B (227 / 50)
  let u := seedCutoff Q B ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)
  let w (r : Fin (N + 1)) := seedCutoff Q (B * r.val) (16 / 5)
  let A := singletonParents N t q j
  (-(∑ r ∈ A, cleanCount N B (B * r.val) (w r))) +
    (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ singletonSeconds N t q j r,
      cleanCount N B (B * r.val * s) (s : ℝ)) -
    (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z)

private theorem singleton_count_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 3) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let z := seedCutoff Q B (227 / 50)
    let u := seedCutoff Q B ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)
    (-manuscriptSingle N B z u) = singletonRemainder N t q j +
      (∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
        cleanCount N B (B * r.1.val * r.2.val) (r.2.val : ℝ)) := by
  intro B Q z u
  let F := manuscriptWSeedFeedbackSingles N t q j
  let A := singletonParents N t q j
  let w (r : Fin (N + 1)) := seedCutoff Q (B * r.val) (16 / 5)
  let C (r : Fin (N + 1)) (s : ℕ) := cleanCount N B (B * r.val * s) (s : ℝ)
  have hA : A ⊆ singleChildren (.w2 0 j) N Q [t.2, t.1, q] (physicalPrime N q) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (singletonPairs_members hp).1
  have hsup (r : Fin (N + 1)) (hr : r ∈ A) :
      profile (relativePrime Q [t.2, t.1, q] r.val) ≤ 16 / 5 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (singletonPairs_window hN ht hq hp).1
  have hsec (r : Fin (N + 1)) : singletonSeconds N t q j r ⊆ primeWindow 1 (w r) z := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpF, hp₁⟩ := Finset.mem_filter.mp hp
    rw [← hp₁]
    exact (singletonPairs_window hN ht hq hpF).2
  have hsum :
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s) =
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ singletonSeconds N t q j r, C r s) +
      (∑ r ∈ F, C r.1 r.2.val) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := A) (g := Prod.fst)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp) (fun r => C r.1 r.2.val)
    rw [← hfib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have himg : (∑ s ∈ singletonSeconds N t q j r, C r s) =
        ∑ p ∈ F.filter (fun p => p.1 = r), C p.1 p.2.val := by
      unfold singletonSeconds
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
      · intro p hp p' hp' heq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
          (Fin.ext heq)
    rw [← himg]
    exact (Finset.sum_sdiff (hsec r)).symm
  have h := manuscriptWSeed_gamma234_buchstab hN ht hq j A hA hsup
  change -manuscriptSingle N B z u =
    (-(∑ r ∈ A, cleanCount N B (B * r.val) (w r))) +
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s) -
      (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z) at h
  rw [h, hsum]
  dsimp only [singletonRemainder, B, z, u, w, Q, A, F, C]
  ring

private def pairFeedbackCount {N : ℕ} (t : ℕ × ℕ) (q : ℕ) (j : Fin 4)
    (r : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  cleanCount N B (B * r.1.val * r.2.val)
    (if j.val < 2 then seedCutoff Q B (227 / 50) else (r.1.val : ℝ))

private def singletonFeedbackCount {N : ℕ} (t : ℕ × ℕ) (q : ℕ)
    (r : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  let B := t.1 * t.2 * q
  cleanCount N B (B * r.1.val * r.2.val) (r.2.val : ℝ)

def manuscriptWSeedOrdinaryFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let z := cut (227 / 50)
  let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) j)
  let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) j)
  let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) j)
  let A := (primeWindow 1 v w ×ˢ primeWindow 1 z u).filter (fun p : ℕ × ℕ =>
    p.2 < p.1 ∧ z < (p.2 : ℝ) ∧ v < (p.1 : ℝ))
  ∑ p ∈ A \ (manuscriptWSeedFeedbackPairs N t q (j.castLE (by decide : 2 ≤ 4))).image
    (fun r => (r.2.val, r.1.val)), cleanCount N B (B * p.2 * p.1) z

def manuscriptWSeedMovingFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let A := manuscriptTuples (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
    (cut (61 / 25)) (cut (11 / 5)) (7 + j.val)
  ∑ l ∈ A \ (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)).image
    (fun r => [r.1.val, r.2.val]), cleanCount N B (B * l.prod) (l.getD (l.length - 2) 0)

private def feedbackTail (N B : ℕ) (cut : ℝ → ℝ) : ℝ :=
  ((secondFunctionalMotherPrefixIndices.drop 2).map
    (manuscriptGamma N B (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)))).sum

/-- The signed cost left after extracting the seven actual feedback sets.
This includes the original anchors, untouched switched tail, and each
explicit complementary finite sum from the earlier occurrences. -/
def manuscriptWSeedFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  4 * cleanCount N B B (cut (227 / 50)) + cleanCount N B B (cut (353 / 100)) +
    (∑ j : Fin 3, singletonRemainder N t q j) +
    (∑ j : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q j) +
    (∑ j : Fin 2, manuscriptWSeedMovingFeedbackRemainder N t q j) + feedbackTail N B cut

/-- The seven positive child counts, with the original window labels
and all cofactor cutoffs retained. -/
def manuscriptWSeedFeedbackCount (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j, singletonFeedbackCount t q r) +
    (∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, pairFeedbackCount t q j r)

/-- The original positive and negative occurrences give seven positive
child counts with the genuine complementary signed cost. -/
theorem manuscriptWSeed_twentyOne_feedback_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    manuscriptWSeedTwentyOne N t q = manuscriptWSeedFeedbackRemainder N t q +
      manuscriptWSeedFeedbackCount N t q := by
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  have hs₀ := singleton_count_split hN ht hq 0
  have hs₁ := singleton_count_split hN ht hq 1
  have hs₂ := singleton_count_split hN ht hq 2
  have hOrd (j : Fin 2) := manuscriptWSeed_gamma56_split hN ht hq j
    (manuscriptWSeedFeedbackPairs N t q (j.castLE (by decide : 2 ≤ 4))) (Finset.filter_subset _ _)
  have hMov (j : Fin 2) := manuscriptWSeed_gamma78_split hN ht hq j
    (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)) (Finset.filter_subset _ _)
  have h5 : manuscriptPair N B z₀ z₂ z₀ z₂ =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 0, pairFeedbackCount t q 0 r) +
        manuscriptWSeedOrdinaryFeedbackRemainder N t q 0 := hOrd 0
  have h6 : manuscriptPair N B z₀ z₁ z₂ z₃ =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 1, pairFeedbackCount t q 1 r) +
        manuscriptWSeedOrdinaryFeedbackRemainder N t q 1 := hOrd 1
  have h7 : manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 7 =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 2, pairFeedbackCount t q 2 r) +
        manuscriptWSeedMovingFeedbackRemainder N t q 0 := hMov 0
  have h8 : manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 8 =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 3, pairFeedbackCount t q 3 r) +
        manuscriptWSeedMovingFeedbackRemainder N t q 1 := hMov 1
  have hsw : manuscriptSwitched N B z₀ z₁ z₂ z₃ z₄ =
      manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 7 +
        (manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 8 + feedbackTail N B cut) := rfl
  change -manuscriptSingle N B z₀ z₄ = singletonRemainder N t q 0 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 0, singletonFeedbackCount t q r) at hs₀
  change -manuscriptSingle N B z₀ z₂ = singletonRemainder N t q 1 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 1, singletonFeedbackCount t q r) at hs₁
  change -manuscriptSingle N B z₀ z₃ = singletonRemainder N t q 2 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 2, singletonFeedbackCount t q r) at hs₂
  change 4 * cleanCount N B B z₀ + cleanCount N B B z₁ -
    manuscriptSingle N B z₀ z₄ - manuscriptSingle N B z₀ z₂ - manuscriptSingle N B z₀ z₃ +
    manuscriptPair N B z₀ z₂ z₀ z₂ + manuscriptPair N B z₀ z₁ z₂ z₃ +
    manuscriptSwitched N B z₀ z₁ z₂ z₃ z₄ = _
  simp only [sub_eq_add_neg, hs₀, hs₁, hs₂, h5, h6, hsw, h7, h8,
    manuscriptWSeedFeedbackRemainder, manuscriptWSeedFeedbackCount,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  dsimp only [B, cut, z₀, z₁]
  ring


/-- The next twenty-one-term cost and its finite correction, summed over
the same seven families and on the same physical level Q. -/
def manuscriptWSeedFeedbackChildBudget (epsilon : ℝ) (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let C (r : Fin (N + 1) × Fin (N + 1)) :=
    let D := B * r.1.val * r.2.val
    manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j, C r) +
    (∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, C r)

/-- One actual substitution of the next counts into Gamma2–Gamma8. The
remainder is the explicit complement and the child comparison has its
original factor 1/5. -/
theorem eventually_manuscriptWSeed_feedback_substitute (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      manuscriptWSeedTwentyOne N t q ≤ manuscriptWSeedFeedbackRemainder N t q +
        manuscriptWSeedFeedbackChildBudget epsilon N t q / 5 := by
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    eventually_manuscriptWSeed_pair_feedback_comparison epsilon heps,
    eventually_manuscriptWSeed_singleton_feedback_comparison epsilon heps] with N hN hp hs
  intro he E t ht q hq
  have hPair (j : Fin 4) (r : Fin (N + 1) × Fin (N + 1))
      (hr : r ∈ manuscriptWSeedFeedbackPairs N t q j) :
      5 * pairFeedbackCount t q j r ≤
        (let D := t.1 * t.2 * q * r.1.val * r.2.val
         let Q := manuscriptPrimeLevel N t
         manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)) := by
    obtain ⟨hr, hpSupport⟩ := Finset.mem_filter.mp hr
    exact hp he E t ht q hq j r hr hpSupport
  have hSingle (j : Fin 3) (r : Fin (N + 1) × Fin (N + 1))
      (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
      5 * singletonFeedbackCount t q r ≤
        (let D := t.1 * t.2 * q * r.1.val * r.2.val
         let Q := manuscriptPrimeLevel N t
         manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)) := by
    obtain ⟨hr₁, hr₂, hw⟩ := singletonPairs_members hr
    exact hs he E t ht q hq j r.1 r.2 hr₁ hr₂ hw
  have hscaled : 5 * manuscriptWSeedFeedbackCount N t q ≤
      manuscriptWSeedFeedbackChildBudget epsilon N t q := by
    unfold manuscriptWSeedFeedbackCount manuscriptWSeedFeedbackChildBudget
    simp only [mul_add, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hSingle j)))
      (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hPair j)))
  rw [manuscriptWSeed_twentyOne_feedback_split hN ht hq]
  linarith only [hscaled]

/-- The substitution is available in the actual sixth-row lower count.
The parent and child corrections are measured at their respective
prefixes, on the same Q, before each division by five. -/
theorem eventually_manuscriptRows_lower_of_feedback_children (epsilon eta delta : ℝ)
    (heps : 0 < epsilon) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E,
        let B := t.1 * t.2
        let Q := manuscriptPrimeLevel N t
        (sourceSieveCount N B (B * N) (manuscriptSeedParentCutoff N t) : ℝ) -
          (∑ q ∈ manuscriptWSeedPrimes N t,
            (manuscriptWSeedFeedbackRemainder N t q +
              manuscriptWSeedFeedbackChildBudget eta N t q / 5 +
              epsilon * Theta N Q {B * q} (fun _ => 1))) / 5) -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  filter_upwards [eventually_manuscriptRows_lower_of_clean_seed epsilon delta heps hdelta,
    eventually_manuscriptWSeed_feedback_substitute eta heta] with N hclean hchild
  intro he E
  refine le_trans (sub_le_sub_right (Finset.sum_le_sum fun t ht => ?_) _) (hclean he E)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro q hq
  exact add_le_add_left (hchild he E t ht q hq) _


end

end ImbalancedChen.P5U6CausalLevelGeometry
