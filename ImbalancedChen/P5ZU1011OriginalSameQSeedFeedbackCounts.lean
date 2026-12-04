import ImbalancedChen.P5ZU1011OriginalSameQSeedFeedbackPairs
import ImbalancedChen.P5U6ManuscriptFeedbackCounts

/-! Exact substitution of the seven already admitted F086 feedback windows
in the original cleaned twenty-one-term count. All complements are retained. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section
open Finset Filter U11Integral Wu2008DoubleSieve
open scoped Classical BigOperators
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedTwentyOneManuscript (manuscriptSingle manuscriptPair manuscriptLocal)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma manuscriptSwitched manuscriptTuples manuscriptBox edge)
open P2EnhancedSeedActualFeedbackAssembly (supportedPair)
open P2EnhancedSeedSingletonPrimitive (parameters parameters_geometry)
open P5U6CausalLevelGeometry (pairPointAt cleanCount_buchstab_of_le manuscriptWSeedChildTwentyOne
  manuscriptWSeedFeedbackTail)

private def singletonParents (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) :=
  (seedFeedbackSingles N Q b j).image Prod.fst

private def singletonSeconds (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) (r : Fin (N + 1)) :=
  ((seedFeedbackSingles N Q b j).filter (fun p => p.1 = r)).image (fun p => p.2.val)

private def singletonRemainder (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) : ℝ :=
  let z := cutoff Q b (227 / 50)
  let u := cutoff Q b (singletonArgs j)
  let w (r : Fin (N + 1)) := cutoff Q (b * r.val) (16 / 5)
  let A := singletonParents N Q b j
  (-(∑ r ∈ A, cleanCount N b (b * r.val) (w r))) +
    (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ singletonSeconds N Q b j r,
      cleanCount N b (b * r.val * s) (s : ℝ)) -
    (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N b (b * p) z)

private theorem singleton_count_split {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (j : Fin 3) :
    -manuscriptSingle N b (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)) =
      singletonRemainder N Q b j +
      ∑ r ∈ seedFeedbackSingles N Q b j, cleanCount N b (b * r.1.val * r.2.val) (r.2.val : ℝ) := by
  let F := seedFeedbackSingles N Q b j
  let A := singletonParents N Q b j
  let z := cutoff Q b (227 / 50)
  let u := cutoff Q b (singletonArgs j)
  let w (r : Fin (N + 1)) := cutoff Q (b * r.val) (16 / 5)
  let C (r : Fin (N + 1)) (s : ℕ) := cleanCount N b (b * r.val * s) (s : ℝ)
  have hA : A.map Fin.valEmbedding ⊆ primeWindow 1 z u := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, _, hlo, hhi⟩ := mem_primeWindow.mp (seedFeedbackSingles_mem_windows hU j hk).1
    exact mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hlo, hhi⟩
  have hcut (r : Fin (N + 1)) (hr : r ∈ A) : w r ≤ z := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hh := mem_primeWindow.mp (seedFeedbackSingles_mem_windows hU j hk).2.1
    exact hh.2.2.1.trans hh.2.2.2.le
  have hsec (r : Fin (N + 1)) : singletonSeconds N Q b j r ⊆ primeWindow 1 (w r) z := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpF, hp₁⟩ := Finset.mem_filter.mp hp
    rw [← hp₁]
    exact (seedFeedbackSingles_mem_windows hU j hpF).2.1
  have hsum : (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s) =
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ singletonSeconds N Q b j r, C r s) +
      (∑ r ∈ F, C r.1 r.2.val) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := A) (g := Prod.fst)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp) (fun r => C r.1 r.2.val)
    rw [← hfib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have himg : (∑ s ∈ singletonSeconds N Q b j r, C r s) =
        ∑ p ∈ F.filter (fun p => p.1 = r), C p.1 p.2.val := by
      unfold singletonSeconds
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
      · intro p hp p' hp' heq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
          (Fin.ext heq)
    rw [← himg]
    exact (Finset.sum_sdiff (hsec r)).symm
  have houter : manuscriptSingle N b z u =
      (∑ r ∈ A, cleanCount N b (b * r.val) z) +
      ∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N b (b * p) z := by
    unfold manuscriptSingle
    rw [← Finset.sum_sdiff hA, Finset.sum_map, add_comm]
    rfl
  have hb : (∑ r ∈ A, cleanCount N b (b * r.val) (w r)) =
      (∑ r ∈ A, cleanCount N b (b * r.val) z) +
      ∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr =>
      cleanCount_buchstab_of_le N b (b * r.val) (hcut r hr)
  change -manuscriptSingle N b z u = _
  rw [houter]
  change -( (∑ r ∈ A, cleanCount N b (b * r.val) z) +
      ∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N b (b * p) z) =
      -(∑ r ∈ A, cleanCount N b (b * r.val) (w r)) +
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ singletonSeconds N Q b j r, C r s) -
      (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N b (b * p) z) +
      ∑ r ∈ F, C r.1 r.2.val
  linarith only [hb, hsum]

private theorem strict_cutoff_of_log {b r : ℕ} {Q s : ℝ}
    (hU : 1 < Q / (b : ℝ)) (hr : r.Prime)
    (h : 1/s < Real.log (r : ℝ) / Real.log (Q / b)) : cutoff Q b s < (r : ℝ) := by
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hU) _)
    (Nat.cast_pos.mpr hr.pos)).mp
  rw [Real.log_rpow (zero_lt_one.trans hU)]
  exact (lt_div_iff₀ (Real.log_pos hU)).mp h

private def ordinaryDomain (Q : ℝ) (b : ℕ) (j : Fin 2) : Finset (ℕ × ℕ) :=
  let z := cutoff Q b (227 / 50)
  let u := cutoff Q b ((![29 / 10, 353 / 100] : Fin 2 → ℝ) j)
  let v := cutoff Q b ((![227 / 50, 29 / 10] : Fin 2 → ℝ) j)
  let w := cutoff Q b ((![29 / 10, 61 / 25] : Fin 2 → ℝ) j)
  (primeWindow 1 v w ×ˢ primeWindow 1 z u).filter
    (fun p => p.2 < p.1 ∧ z < (p.2 : ℝ) ∧ v < (p.1 : ℝ))

private def ordinaryRemainder (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 2) : ℝ :=
  ∑ p ∈ ordinaryDomain Q b j \
      (seedFeedbackPairs N Q b (j.castLE (by decide : 2 ≤ 4))).image (fun r => (r.2.val, r.1.val)),
    cleanCount N b (b * p.2 * p.1) (cutoff Q b (227 / 50))

private theorem ordinary_count_split {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    (j : Fin 2) :
    let z := cutoff Q b (227 / 50)
    let u := cutoff Q b ((![29 / 10, 353 / 100] : Fin 2 → ℝ) j)
    let v := cutoff Q b ((![227 / 50, 29 / 10] : Fin 2 → ℝ) j)
    let w := cutoff Q b ((![29 / 10, 61 / 25] : Fin 2 → ℝ) j)
    manuscriptPair N b z u v w =
      (∑ r ∈ seedFeedbackPairs N Q b (j.castLE (by decide : 2 ≤ 4)),
        cleanCount N b (b * r.1.val * r.2.val) z) + ordinaryRemainder N Q b j := by
  intro z u v w
  let k := j.castLE (by decide : 2 ≤ 4)
  let F := seedFeedbackPairs N Q b k
  let A := ordinaryDomain Q b j
  let toPair : (Fin (N + 1) × Fin (N + 1)) ↪ (ℕ × ℕ) :=
    ⟨fun r => (r.2.val, r.1.val), fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.snd h))
      (Fin.ext (congrArg Prod.fst h))⟩
  have hsub : F.map toPair ⊆ A := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    have hm := (Finset.mem_filter.mp hr).2
    have hw := seedFeedbackPairs_mem_window hU k hr
    have hmem : (r.1.val, r.2.val) ∈ seedOrdinaryPairPrimes N Q b j := by
      fin_cases j <;> exact hw
    obtain ⟨hwin, hord⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1
    obtain ⟨hs, hl⟩ := Finset.mem_product.mp hwin
    obtain ⟨hsp, _, hsl, hsh⟩ := mem_primeWindow.mp hs
    obtain ⟨hlp, _, hll, hlh⟩ := mem_primeWindow.mp hl
    have hg := P5OriginalFeedbackDomains.W2PairDomain_gates parameters_geometry k hm.2.2.1
    have hslo : z < (r.1.val : ℝ) := strict_cutoff_of_log hU hsp hg.1
    have hllo : v < (r.2.val : ℝ) := by
      fin_cases j
      · exact hslo.trans (by exact_mod_cast hord)
      · have hd := hm.2.2.1
        change 1/(227/50 : ℝ) < pairPointAt (Q / b) (r.1.val, r.2.val) 0 ∧
          pairPointAt (Q / b) (r.1.val, r.2.val) 0 < 1/(353/100 : ℝ) ∧
          1/(29/10 : ℝ) < pairPointAt (Q / b) (r.1.val, r.2.val) 1 ∧
          pairPointAt (Q / b) (r.1.val, r.2.val) 1 < 1/(61/25 : ℝ) at hd
        exact strict_cutoff_of_log hU hlp hd.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_primeWindow.mpr ⟨hlp, Nat.coprime_one_right _, hll, hlh⟩,
       mem_primeWindow.mpr ⟨hsp, Nat.coprime_one_right _, hsl, hsh⟩⟩,
      hord, hslo, hllo⟩
  let f (p : ℕ × ℕ) := cleanCount N b (b * p.2 * p.1) z
  change manuscriptPair N b z u v w = (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) z) +
    ∑ p ∈ A \ F.image (fun r => (r.2.val, r.1.val)), f p
  calc
    _ = ∑ p ∈ A, f p := by
      simp only [manuscriptPair, A, ordinaryDomain, f, Finset.sum_filter, Finset.sum_product]
      rfl
    _ = (∑ p ∈ A \ F.map toPair, f p) + ∑ p ∈ F.map toPair, f p := (Finset.sum_sdiff hsub).symm
    _ = _ := by
      rw [Finset.sum_map, Finset.map_eq_image, add_comm]
      rfl

private def movingRemainder (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 2) : ℝ :=
  let cut := cutoff Q b
  let A := manuscriptTuples (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
    (cut (61 / 25)) (cut (11 / 5)) (7 + j.val)
  ∑ l ∈ A \ (seedFeedbackPairs N Q b (Fin.natAdd 2 j)).image (fun r => [r.1.val, r.2.val]),
    cleanCount N b (b * l.prod) (l.getD (l.length - 2) 0)

private theorem moving_count_split {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (j : Fin 2) :
    let cut := cutoff Q b
    manuscriptGamma N b (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)) (7 + j.val) =
      (∑ r ∈ seedFeedbackPairs N Q b (Fin.natAdd 2 j),
        cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) + movingRemainder N Q b j := by
  intro cut
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  let i := 7 + j.val
  let A := manuscriptTuples z₀ z₁ z₂ z₃ z₄ i
  let F := seedFeedbackPairs N Q b (Fin.natAdd 2 j)
  let toWord : (Fin (N + 1) × Fin (N + 1)) ↪ List ℕ :=
    ⟨fun r => [r.1.val, r.2.val], fun p r h => by
      have h₁ : p.1.val = r.1.val := congrArg (fun l : List ℕ => l.getD 0 0) h
      have h₂ : p.2.val = r.2.val := congrArg (fun l : List ℕ => l.getD 1 0) h
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)⟩
  have hsub : F.map toWord ⊆ A := by
    intro l hl
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hl
    have hm := (Finset.mem_filter.mp hr).2
    have hwin := seedFeedbackPairs_mem_window hU (Fin.natAdd 2 j) hr
    have hmem : (r.1.val, r.2.val) ∈ seedMovingPairPrimes N Q b j := by
      fin_cases j <;> exact hwin
    obtain ⟨hprod, hord⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hsmall, hlarge⟩ := Finset.mem_product.mp hprod
    obtain ⟨hsp, _, _, hshi⟩ := mem_primeWindow.mp hsmall
    have hlargeData : r.2.val.Prime ∧ (r.2.val : ℝ) < (if j = 0 then z₁ else z₂) := by
      fin_cases j
      · change r.2.val ∈ primeWindow N z₀ z₁ at hlarge
        exact ⟨(mem_primeWindow.mp hlarge).1, (mem_primeWindow.mp hlarge).2.2.2⟩
      · change r.2.val ∈ primeWindow N z₁ z₂ at hlarge
        exact ⟨(mem_primeWindow.mp hlarge).1, (mem_primeWindow.mp hlarge).2.2.2⟩
    obtain ⟨hlp, hlhi⟩ := hlargeData
    obtain ⟨h01, h12, h23, h34⟩ := P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU.le
    have hg := P5OriginalFeedbackDomains.W2PairDomain_gates parameters_geometry (Fin.natAdd 2 j) hm.2.2.1
    have hlo : z₀ < (r.1.val : ℝ) := strict_cutoff_of_log hU hsp hg.1
    have hlt : (r.1.val : ℝ) < r.2.val := by exact_mod_cast hord
    have hhi : (r.2.val : ℝ) < z₂ := by
      fin_cases j
      · exact (show (r.2.val : ℝ) < z₁ from hlhi).trans_le h12
      · exact hlhi
    have htop : (r.2.val : ℝ) < z₄ + 1 := (hhi.trans_le (h23.trans h34)).trans (lt_add_one z₄)
    have hp := mem_primeWindow.mpr ⟨hsp, Nat.coprime_one_right _, hlo.le, hlt.trans htop⟩
    have hq := mem_primeWindow.mpr ⟨hlp, Nat.coprime_one_right _, (hlo.trans hlt).le, htop⟩
    have hlen : (manuscriptBox i).length = 2 := by fin_cases j <;> rfl
    unfold A manuscriptTuples
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hlen, secondFunctionalMother_tuple_mem]
      change [r.1.val, r.2.val].length = 2 ∧ [r.1.val, r.2.val].Pairwise (· < ·) ∧
        ∀ p ∈ [r.1.val, r.2.val], p ∈ primeWindow 1 z₀ (z₄ + 1)
      exact ⟨rfl, by simpa using hord, by simpa using And.intro hp hq⟩
    · fin_cases j
      · have hlargeHi : (r.2.val : ℝ) < z₁ := hlhi
        exact .cons ⟨hlo, hlt.trans hlargeHi⟩ (.cons ⟨hlo.trans hlt, hlargeHi⟩ .nil)
      · have hd := hm.2.2.1
        change 1/(227/50 : ℝ) < pairPointAt (Q / b) (r.1.val, r.2.val) 0 ∧
          pairPointAt (Q / b) (r.1.val, r.2.val) 0 < 1/(353/100 : ℝ) ∧
          1/(353/100 : ℝ) < pairPointAt (Q / b) (r.1.val, r.2.val) 1 ∧
          pairPointAt (Q / b) (r.1.val, r.2.val) 1 < 1/(29/10 : ℝ) at hd
        have hmid : z₁ < (r.2.val : ℝ) := strict_cutoff_of_log hU hlp hd.2.2.1
        exact .cons ⟨hlo, hshi⟩ (.cons ⟨hmid, hhi⟩ .nil)
  let f (l : List ℕ) := cleanCount N b (b * l.prod) (l.getD (l.length - 2) 0)
  change manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ i =
    (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) +
      ∑ l ∈ A \ F.image (fun r => [r.1.val, r.2.val]), f l
  calc
    _ = ∑ l ∈ A, f l := rfl
    _ = (∑ l ∈ A \ F.map toWord, f l) + ∑ l ∈ F.map toWord, f l := (Finset.sum_sdiff hsub).symm
    _ = _ := by
      rw [Finset.sum_map, Finset.map_eq_image, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      change cleanCount N b (b * [r.1.val, r.2.val].prod)
        (([r.1.val, r.2.val].getD ([r.1.val, r.2.val].length - 2) 0 : ℕ) : ℝ) = _
      simp [mul_assoc]

/-- The signed complement on the SAME cleaned parent: original anchors,
all complementary windows, and the complete untouched Γ9–Γ21 tail. -/
def seedFeedbackRemainder (N : ℕ) (Q : ℝ) (b : ℕ) : ℝ :=
  let cut := cutoff Q b
  4 * cleanCount N b b (cut (227 / 50)) + cleanCount N b b (cut (353 / 100)) +
    (∑ j : Fin 3, singletonRemainder N Q b j) +
    (∑ j : Fin 2, ordinaryRemainder N Q b j) +
    (∑ j : Fin 2, movingRemainder N Q b j) + manuscriptWSeedFeedbackTail N b cut

/-- All seven extracted counts are positive occurrences; the negative
singletons were expanded before extraction. -/
def seedFeedbackCount (N : ℕ) (Q : ℝ) (b : ℕ) : ℝ :=
  (∑ j : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b j,
    cleanCount N b (b * r.1.val * r.2.val) (r.2.val : ℝ)) +
  ∑ j : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b j,
    cleanCount N b (b * r.1.val * r.2.val)
      (if j.val < 2 then cutoff Q b (227 / 50) else (r.1.val : ℝ))

/-- Exact finite substitution in the frozen 21-term count on the same
actual parent product and total level. No analytic error is removed here. -/
theorem seed_twentyOne_feedback_split {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) :
    manuscriptWSeedChildTwentyOne N b Q =
      seedFeedbackRemainder N Q b + seedFeedbackCount N Q b := by
  let cut := cutoff Q b
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  have hs₀ := singleton_count_split (N := N) hU 0
  have hs₁ := singleton_count_split (N := N) hU 1
  have hs₂ := singleton_count_split (N := N) hU 2
  have h5 : manuscriptPair N b z₀ z₂ z₀ z₂ =
      (∑ r ∈ seedFeedbackPairs N Q b 0, cleanCount N b (b * r.1.val * r.2.val) z₀) +
        ordinaryRemainder N Q b 0 := ordinary_count_split hU 0
  have h6 : manuscriptPair N b z₀ z₁ z₂ z₃ =
      (∑ r ∈ seedFeedbackPairs N Q b 1, cleanCount N b (b * r.1.val * r.2.val) z₀) +
        ordinaryRemainder N Q b 1 := ordinary_count_split hU 1
  have h7 : manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ 7 =
      (∑ r ∈ seedFeedbackPairs N Q b 2, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) +
        movingRemainder N Q b 0 := moving_count_split hU 0
  have h8 : manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ 8 =
      (∑ r ∈ seedFeedbackPairs N Q b 3, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) +
        movingRemainder N Q b 1 := moving_count_split hU 1
  have hsw : manuscriptSwitched N b z₀ z₁ z₂ z₃ z₄ =
      manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ 7 +
        (manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ 8 + manuscriptWSeedFeedbackTail N b cut) := rfl
  change -manuscriptSingle N b z₀ z₄ = singletonRemainder N Q b 0 +
    (∑ r ∈ seedFeedbackSingles N Q b 0, cleanCount N b (b * r.1.val * r.2.val) (r.2.val : ℝ)) at hs₀
  change -manuscriptSingle N b z₀ z₂ = singletonRemainder N Q b 1 +
    (∑ r ∈ seedFeedbackSingles N Q b 1, cleanCount N b (b * r.1.val * r.2.val) (r.2.val : ℝ)) at hs₁
  change -manuscriptSingle N b z₀ z₃ = singletonRemainder N Q b 2 +
    (∑ r ∈ seedFeedbackSingles N Q b 2, cleanCount N b (b * r.1.val * r.2.val) (r.2.val : ℝ)) at hs₂
  change 4 * cleanCount N b b z₀ + cleanCount N b b z₁ -
    manuscriptSingle N b z₀ z₄ - manuscriptSingle N b z₀ z₂ - manuscriptSingle N b z₀ z₃ +
    manuscriptPair N b z₀ z₂ z₀ z₂ + manuscriptPair N b z₀ z₁ z₂ z₃ +
    manuscriptSwitched N b z₀ z₁ z₂ z₃ z₄ = _
  simp only [sub_eq_add_neg, hs₀, hs₁, hs₂, h5, h6, hsw, h7, h8,
    seedFeedbackRemainder, seedFeedbackCount, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  dsimp only [cut, z₀, z₁]
  norm_num
  ring


open P2EnhancedLiteralSieveError (literalCarrier literalCount mem_literalCarrier_iff)
open P5U1011JointOverlap (joint_carrier_order)

/-- The actual selected ordinary four-prefix count enters the clean
twenty-one-term decomposition, paying the existing manuscript trim
allowance at the original common level. The source is already literally
rough, so no replacement by an unverified masked-quotient equality is used. -/
theorem eventually_cell_short_seed_feedback_split {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
        (∑ t ∈ S, (seedFeedbackRemainder N Q (fullPrefix t) + seedFeedbackCount N Q (fullPrefix t))) +
        epsilon * Theta N Q D (fun _ => 1) := by
  intro B p level hshort
  let a : ℝ := 417 / 5000
  obtain ⟨T, hT, hpay⟩ := P2EnhancedTwentyOneManuscript.twentyOne_manuscript_comparison_on_labels
    (ι := Four) (eta := a / (227 / 50)) (by norm_num [a]) hepsilon
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop T] with N hNT
  intro hEven Q S D
  have hN4 : 4 ≤ N := hT.trans hNT
  have hN : 1 < N := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hN1
  have hS (t : Four) (ht : t ∈ S) : t ∈ P5U1011JointOverlap.jointSelector N E :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hcell (t : Four) (ht : t ∈ S) :
      1 < Q / (fullPrefix t : ℝ) ∧ cutoff Q (fullPrefix t) (11 / 5) ≤ (t.1.2 : ℝ) ∧
        (N : ℝ) ^ (a / (227 / 50)) ≤ cutoff Q (fullPrefix t) (227 / 50) := by
    obtain ⟨hRa, hZ, hshortCut⟩ := cell_row_bounds hN E heta j ht hprofile hshort
    have hR := (Real.one_lt_rpow hN1 (by norm_num [a] : 0 < a)).trans_le hRa
    refine ⟨hR, hshortCut.trans (hZ.trans (by exact_mod_cast (joint_carrier_order (hS t ht)).2.2.2.2.1.le)), ?_⟩
    calc
      _ = ((N : ℝ) ^ a) ^ (1 / (227 / 50) : ℝ) := by
        rw [← Real.rpow_mul hNp.le, div_eq_mul_inv, one_div]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le a) hRa (by norm_num)
  have hpoint (t : Four) (ht : t ∈ S) :
      U11Adaptive.weight N t ≤ literalCount N (fullPrefix t) (cutoff Q (fullPrefix t) (11 / 5)) := by
    change ((chenSiftedQuotientPrimeSource N (P5U10OriginalMean.multiplier t) (t.1.2 : ℝ)).card : ℝ) ≤ _
    rw [← fullPrefix_eq_multiplier, chenSiftedQuotientPrimeSource_card]
    unfold literalCount
    exact_mod_cast (Finset.card_le_card (by
      intro P hP
      obtain ⟨hP, hb, hrough⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPN, hp, _⟩ := mem_chenAdditivePrimeCarrier.mp hP
      exact (mem_literalCarrier_iff hN4 hEven).mpr
        ⟨hPN, hp, hb, fun q hq hqz hqd =>
          (not_le_of_gt hqz) ((hcell t ht).2.1.trans (hrough q hq hqd))⟩ :
      (chenAdditivePrimeCarrier N).filter (fun P => ChenQuotient (fullPrefix t) (t.1.2 : ℝ) (N - P)) ⊆
        literalCarrier N (fullPrefix t) (cutoff Q (fullPrefix t) (11 / 5))))
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hb (t : Four) (ht : t ∈ S) : 0 < fullPrefix t :=
    Finset.prod_pos (fun i _ => (slots_prime (hS t ht) i).pos)
  have hprimes (t : Four) (ht : t ∈ S) (q : ℕ) (hq : q ∈ (fullPrefix t).primeFactors) :
      (N : ℝ) ^ (a / (227 / 50)) ≤ (q : ℝ) := by
    obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    change q ∣ ∏ i : Fin 4, slots t i at hqd
    obtain ⟨i, _, hqi⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (slots t)).mp hqd
    have heq := (Nat.prime_dvd_prime_iff_eq hqP (slots_prime (hS t ht) i)).mp hqi
    rw [heq]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num [a])).trans (joint_slot_floor hN (hS t ht) i)
  have hcmp := hpay N hNT hEven Q S fullPrefix (fun _ => 1)
    (11 / 5) (227 / 50) (353 / 100) (29 / 10) (61 / 25) hQN
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb (fun _ _ => zero_le_one) (fun t ht => (hcell t ht).1) hprimes
    (fun t ht => (hcell t ht).2.2)
  simp only [one_mul] at hcmp
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono (fun t ht => hS t ht)
  have htheta : Theta N Q D (fun _ => 1) =
      4 * AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N *
        ∑ t ∈ S, wuSingularSeries (fullPrefix t * N) /
          ((Nat.totient (fullPrefix t) : ℝ) * Real.log (Q / fullPrefix t)) := by
    unfold Theta D
    rw [Finset.sum_image huniq]
    simp only [one_mul]
  have hsplit : (∑ t ∈ S, manuscriptWSeedChildTwentyOne N (fullPrefix t) Q) =
      ∑ t ∈ S, (seedFeedbackRemainder N Q (fullPrefix t) + seedFeedbackCount N Q (fullPrefix t)) :=
    Finset.sum_congr rfl (fun t ht => seed_twentyOne_feedback_split (N := N) (hcell t ht).1)
  change 5 * (∑ t ∈ S, literalCount N (fullPrefix t) (cutoff Q (fullPrefix t) (11 / 5))) ≤
    (∑ t ∈ S, manuscriptWSeedChildTwentyOne N (fullPrefix t) Q) +
      epsilon * _ at hcmp
  rw [← htheta, hsplit] at hcmp
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (by norm_num)).trans hcmp

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
