import ImbalancedChen.P5ZU1011OriginalSameQSeedFeedbackPairs
import ImbalancedChen.P5U6ManuscriptFeedbackCounts
import ImbalancedChen.P5ZU1011OriginalSameQSeedSwitchedBulk
import ImbalancedChen.P2OriginalSelectedNativeSmallExtension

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


open P5U6CausalLevelGeometry (pairResidualLog cleanCount_le_literalCount_of_cutoff_le)
open P2EnhancedSeedSingletonPrimitive (a0)

/-- The existing child comparison is applied at the actual residual scale.
The residual fraction and the two prime bounds are exactly the original
supported windows' inequalities. -/
private theorem child_scope {N b : ℕ} {Q aPrev : ℝ} {r : Fin (N + 1) × Fin (N + 1)}
    (hN : 1 < N) (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : aPrev ≤ Real.log (Q / b) / Real.log (N : ℝ))
    (hp : r.1.val.Prime) (hq : r.2.val.Prime)
    (hrem : (1 / 5 : ℝ) ≤ 1 - pairPointAt (Q / b) (r.1.val, r.2.val) 0 -
      pairPointAt (Q / b) (r.1.val, r.2.val) 1)
    (hsmall : (1 - pairPointAt (Q / b) (r.1.val, r.2.val) 0 -
      pairPointAt (Q / b) (r.1.val, r.2.val) 1) / (11 / 5) ≤
      pairPointAt (Q / b) (r.1.val, r.2.val) 0)
    (hlarge : (1 - pairPointAt (Q / b) (r.1.val, r.2.val) 0 -
      pairPointAt (Q / b) (r.1.val, r.2.val) 1) / (11 / 5) ≤
      pairPointAt (Q / b) (r.1.val, r.2.val) 1) :
    let D := b * r.1.val * r.2.val
    1 < Q / (D : ℝ) ∧
      (N : ℝ) ^ (aPrev / (5 * (227 / 50))) ≤ cutoff Q D (227 / 50) ∧
      cutoff Q D (11 / 5) ≤ (r.1.val : ℝ) ∧ cutoff Q D (11 / 5) ≤ (r.2.val : ℝ) := by
  intro D
  let U := Q / (b : ℝ)
  let x := pairPointAt U (r.1.val, r.2.val)
  let c := 1 - x 0 - x 1
  have hlogU := Real.log_pos hU
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hNr
  have hQ : 0 < Q := (Nat.cast_pos.mpr hb).trans (by
    have h := (lt_div_iff₀ (Nat.cast_pos.mpr hb)).mp hU
    simpa only [one_mul] using h)
  have hR0 : 0 < Q / (D : ℝ) := div_pos hQ (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hb hp.pos) hq.pos))
  have hlog : Real.log (Q / (D : ℝ)) = Real.log U * c :=
    pairResidualLog (b := b) (Q := Q) (p := (r.1.val, r.2.val)) hU hp hq
  have hR : 1 < Q / (D : ℝ) :=
    (Real.log_pos_iff hR0.le).mp (hlog ▸ mul_pos hlogU (lt_of_lt_of_le (by norm_num) hrem))
  have hscaled : (aPrev / 5) * Real.log (N : ℝ) ≤ Real.log (Q / (D : ℝ)) := by
    rw [hlog]
    have hh := (le_div_iff₀ hlogN).mp hL
    have hcc : (1 / 5 : ℝ) ≤ c := hrem
    nlinarith only [mul_le_mul_of_nonneg_left hcc hlogU.le, hh]
  have hpow : (N : ℝ) ^ (aPrev / (5 * (227 / 50))) ≤ cutoff Q D (227 / 50) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
      (Real.rpow_pos_of_pos hR0 _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hNr), Real.log_rpow hR0]
    calc
      _ = (1 / (227 / 50 : ℝ)) * (aPrev / 5 * Real.log (N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by norm_num)
  have hfirst : cutoff Q D (11 / 5) ≤ (r.1.val : ℝ) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hR0 _) (Nat.cast_pos.mpr hp.pos)).mp
    rw [Real.log_rpow hR0, hlog]
    have hx : x 0 * Real.log U = Real.log (r.1.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hh := mul_le_mul_of_nonneg_right hsmall hlogU.le
    change c / (11 / 5) * Real.log U ≤ x 0 * Real.log U at hh
    nlinarith only [hh, hx]
  have hsecond : cutoff Q D (11 / 5) ≤ (r.2.val : ℝ) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hR0 _) (Nat.cast_pos.mpr hq.pos)).mp
    rw [Real.log_rpow hR0, hlog]
    have hx : x 1 * Real.log U = Real.log (r.2.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hh := mul_le_mul_of_nonneg_right hlarge hlogU.le
    change c / (11 / 5) * Real.log U ≤ x 1 * Real.log U at hh
    nlinarith only [hh, hx]
  exact ⟨hR, hpow, hfirst, hsecond⟩

/-- The nested negative-singleton windows have precisely the original
child cutoff and residual lower bound, with the included inner endpoint. -/
private theorem singleton_child_scope {N b : ℕ} {Q aPrev : ℝ} (hN : 1 < N)
    (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : aPrev ≤ Real.log (Q / b) / Real.log (N : ℝ))
    (j : Fin 3) {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ seedFeedbackSingles N Q b j) :
    let D := b * r.1.val * r.2.val
    1 < Q / (D : ℝ) ∧
      (N : ℝ) ^ (aPrev / (5 * (227 / 50))) ≤ cutoff Q D (227 / 50) ∧
      cutoff Q D (11 / 5) ≤ (r.1.val : ℝ) ∧ cutoff Q D (11 / 5) ≤ (r.2.val : ℝ) := by
  have hm := (Finset.mem_filter.mp hr).2
  let x := pairPointAt (Q / b) (r.1.val, r.2.val)
  have hu : x 0 ∈ Set.Ioo a0 (P2EnhancedSeedSingletonPrimitive.cap j) := hm.2.2.1
  have hv : x 1 < a0 := hm.2.2.2.2
  have hlow : (1 - x 0) / (16 / 5) ≤ x 1 := hm.2.2.2.1
  have hcap := (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
  have huHi := hu.2.trans_le hcap
  have hrem : (1 / 5 : ℝ) ≤ 1 - x 0 - x 1 := by
    norm_num [a0] at hv
    linarith only [huHi, hv]
  have hlast : (1 - x 0 - x 1) / (11 / 5) ≤ x 1 := by linarith only [hlow]
  have hfirst := hlast.trans (hv.trans hu.1).le
  exact child_scope hN hb hU hL hm.1.1 hm.2.1.1 hrem hfirst hlast

/-- The four supported pair windows use their original fixed or moving
cutoff, in addition to the two actual child-prime bounds. -/
private theorem pair_child_scope {N b : ℕ} {Q aPrev : ℝ} (hN : 1 < N)
    (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : aPrev ≤ Real.log (Q / b) / Real.log (N : ℝ))
    (j : Fin 4) {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ seedFeedbackPairs N Q b j) :
    let D := b * r.1.val * r.2.val
    1 < Q / (D : ℝ) ∧
      (N : ℝ) ^ (aPrev / (5 * (227 / 50))) ≤ cutoff Q D (227 / 50) ∧
      cutoff Q D (11 / 5) ≤ (r.1.val : ℝ) ∧ cutoff Q D (11 / 5) ≤ (r.2.val : ℝ) ∧
      cutoff Q D (11 / 5) ≤ (if j.val < 2 then cutoff Q b (227 / 50) else (r.1.val : ℝ)) := by
  intro D
  have hm := (Finset.mem_filter.mp hr).2
  let U := Q / (b : ℝ)
  let x := pairPointAt U (r.1.val, r.2.val)
  let c := 1 - x 0 - x 1
  have hx : x ∈ supportedPair j := hm.2.2
  have hrem : (1 / 5 : ℝ) ≤ c :=
    (P5OriginalFeedbackDomains.W2PairDomain_geometry parameters_geometry j hx.1).2
  have hg := P5OriginalFeedbackDomains.W2PairDomain_gates parameters_geometry j hx.1
  have hu : (50 / 227 : ℝ) < x 0 := by
    have hh := hg.1
    norm_num [P5OriginalActionMassBound.a0, parameters] at hh
    exact hh
  have hord : x 0 < x 1 := hg.2.1
  have hsupport : P5OriginalFeedbackDomains.pairProfile parameters j x ≤ (11 / 5 : ℝ) := hx.2
  have hfirst : c / (11 / 5) ≤ x 0 := by
    rw [P5OriginalFeedbackDomains.pairProfile] at hsupport
    split_ifs at hsupport with hj
    · change (227 / 50 : ℝ) * c ≤ 11 / 5 at hsupport
      linarith only [hsupport, hu]
    · change c / x 0 ≤ 11 / 5 at hsupport
      have hu0 : 0 < x 0 := (by norm_num : (0 : ℝ) < 50 / 227).trans hu
      have hh := (div_le_iff₀ hu0).mp hsupport
      linarith only [hh]
  have hsecond := hfirst.trans hord.le
  obtain ⟨hR, hpow, hp, hq⟩ := child_scope hN hb hU hL hm.1.1 hm.2.1.1 hrem hfirst hsecond
  refine ⟨hR, hpow, hp, hq, ?_⟩
  split_ifs with hj
  · rw [P5OriginalFeedbackDomains.pairProfile, if_pos hj] at hsupport
    change (227 / 50 : ℝ) * c ≤ 11 / 5 at hsupport
    have hlog : Real.log (Q / (D : ℝ)) = Real.log U * c :=
      pairResidualLog (b := b) (Q := Q) (p := (r.1.val, r.2.val)) hU hm.1.1 hm.2.1.1
    have hR0 := zero_lt_one.trans hR
    have hU0 := zero_lt_one.trans hU
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hR0, Real.log_rpow hU0, hlog]
    have hh := mul_le_mul_of_nonneg_right hsupport (Real.log_pos hU).le
    nlinarith only [hh]
  · exact hp

/-- The original child RHS and trim allowance, with each of the seven
occurrences retained as a separate label at its same total Q. -/
def seedFeedbackChildBudget (epsilon : ℝ) (N : ℕ) (Q : ℝ) (b : ℕ) : ℝ :=
  let C (r : Fin (N + 1) × Fin (N + 1)) :=
    let D := b * r.1.val * r.2.val
    manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)
  (∑ j : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b j, C r) +
    ∑ j : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b j, C r

/-- Uniform actual child comparison on the seven admitted windows. This
instantiates the existing manuscript comparison, not a new sieve bound. -/
theorem eventually_cell_feedback_child_comparison {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j),
      let Q := (N : ℝ) ^ level
      let b := fullPrefix t
      5 * seedFeedbackCount N Q b ≤ seedFeedbackChildBudget epsilon N Q b := by
  intro B p level hshort
  let e : ℝ := 417 / 5000 / (5 * (227 / 50))
  obtain ⟨T, hT, hcmp⟩ := P2EnhancedTwentyOneManuscript.twentyOne_manuscript_comparison_on_labels
    (ι := Unit) (eta := e) (by norm_num [e]) hepsilon
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop T] with N hNT
  intro he t ht Q b
  have hN4 := hT.trans hNT
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  obtain ⟨hRa, _, _⟩ := cell_row_bounds hN E heta j ht hprofile hshort
  have hU : 1 < Q / (b : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num : (0 : ℝ) < 417/5000)).trans_le hRa
  have hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ (Real.log_pos hNr)).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hRa
    rw [Real.log_rpow hNp] at hh
    simpa only [mul_comm] using hh
  have hold (q : ℕ) (hq : q ∈ b.primeFactors) : (N : ℝ) ^ e ≤ (q : ℝ) := by
    obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    change q ∣ ∏ i : Fin 4, slots t i at hqd
    obtain ⟨i, _, hqi⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (slots t)).mp hqd
    rw [(Nat.prime_dvd_prime_iff_eq hqP (slots_prime hs i)).mp hqi]
    exact (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e])).trans (joint_slot_floor hN hs i)
  have hc (r : Fin (N + 1) × Fin (N + 1)) (z : ℝ)
      (hp : r.1.val.Prime) (hq : r.2.val.Prime)
      (hR : 1 < Q / ((b * r.1.val * r.2.val : ℕ) : ℝ))
      (hpow : (N : ℝ) ^ e ≤ cutoff Q (b * r.1.val * r.2.val) (227 / 50))
      (hz₁ : cutoff Q (b * r.1.val * r.2.val) (11 / 5) ≤ (r.1.val : ℝ))
      (hz₂ : cutoff Q (b * r.1.val * r.2.val) (11 / 5) ≤ (r.2.val : ℝ))
      (hz : cutoff Q (b * r.1.val * r.2.val) (11 / 5) ≤ z) :
      let D := b * r.1.val * r.2.val
      5 * cleanCount N b D z ≤
        manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1) := by
    intro D
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hb hp.pos) hq.pos
    have hlo := hpow.trans (Real.rpow_le_rpow_of_exponent_le hR.le
      (by norm_num : (1 / (227 / 50 : ℝ)) ≤ 1 / (11 / 5)))
    have hprimes (k : ℕ) (hk : k ∈ D.primeFactors) : (N : ℝ) ^ e ≤ (k : ℝ) := by
      obtain ⟨hkp, hdiv, _⟩ := Nat.mem_primeFactors.mp hk
      rcases hkp.dvd_mul.mp hdiv with hd | hds
      · rcases hkp.dvd_mul.mp hd with hbb | hdr
        · exact hold k (Nat.mem_primeFactors.mpr ⟨hkp, hbb, hb.ne'⟩)
        · rw [((Nat.dvd_prime hp).mp hdr).resolve_left hkp.ne_one]
          exact hlo.trans hz₁
      · rw [((Nat.dvd_prime hq).mp hds).resolve_left hkp.ne_one]
        exact hlo.trans hz₂
    have hcount := cleanCount_le_literalCount_of_cutoff_le (B := b) (D := D) hN4 he hz
    have hh := hcmp N hNT he Q {()} (fun _ => D) (fun _ => 1)
      (11 / 5) (227 / 50) (353 / 100) (29 / 10) (61 / 25) hQN
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => hD) (fun _ _ => zero_le_one) (fun _ _ => hR)
      (fun _ _ => hprimes) (fun _ _ => hpow)
    exact (mul_le_mul_of_nonneg_left hcount (by norm_num)).trans
      (by simpa only [Finset.sum_singleton, one_mul, manuscriptWSeedChildTwentyOne, Theta] using hh)
  unfold seedFeedbackCount seedFeedbackChildBudget
  simp only [mul_add, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r hr
    have hm := (Finset.mem_filter.mp hr).2
    obtain ⟨hR, hpow, hz₁, hz₂⟩ := singleton_child_scope hN hb hU hL k hr
    exact hc r _ hm.1.1 hm.2.1.1 hR hpow hz₁ hz₂ hz₂
  · apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r hr
    have hm := (Finset.mem_filter.mp hr).2
    obtain ⟨hR, hpow, hz₁, hz₂, hz⟩ := pair_child_scope hN hb hU hL k hr
    exact hc r _ hm.1.1 hm.2.1.1 hR hpow hz₁ hz₂ hz

/-- The actual F086 count after one original feedback substitution.
The parent trim and the child trim remain separately visible. -/
theorem eventually_cell_short_seed_feedback_substitute {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon childError : ℝ) (hepsilon : 0 < epsilon) (hdelta : 0 < childError) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
        (∑ t ∈ S, (seedFeedbackRemainder N Q (fullPrefix t) +
          seedFeedbackChildBudget childError N Q (fullPrefix t) / 5)) +
        epsilon * Theta N Q D (fun _ => 1) := by
  intro B p level hshort
  filter_upwards [eventually_cell_short_seed_feedback_split E heta j hordinary epsilon hepsilon hshort,
    eventually_cell_feedback_child_comparison E heta j hordinary childError hdelta hshort] with N hsplit hcmp
  intro he Q S D
  have hstart : 5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
      (∑ t ∈ S, (seedFeedbackRemainder N Q (fullPrefix t) +
        seedFeedbackCount N Q (fullPrefix t))) + epsilon * Theta N Q D (fun _ => 1) := hsplit he
  refine hstart.trans (add_le_add (Finset.sum_le_sum ?_) le_rfl)
  intro t ht
  have hh : 5 * seedFeedbackCount N Q (fullPrefix t) ≤
      seedFeedbackChildBudget childError N Q (fullPrefix t) := hcmp he t ht
  exact add_le_add le_rfl (by linarith only [hh])

open P5U6CausalLevelGeometry (a seed_pair_geometry nativeUpperRemainder
  manuscriptNativePairAPPart_all prime_prefix_count_le manuscriptWSeedOrdinaryPairIntegral
  manuscriptWSeedMovingPairIntegral)
open P2EnhancedTwentyOneTrimError (cleanCarrier)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

/-- Same two original pair families, with the extracted occurrences removed.
The mask 1 is used only to account for the original cleaned centre outputs. -/
private def retainedPairFamily (moving : Bool) (mask : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) :=
  if moving then seedMovingPairPrimes mask Q b i else seedOrdinaryPairPrimes mask Q b i

private def extractedPairSet (moving : Bool) (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) :=
  (seedFeedbackPairs N Q b (if moving then Fin.natAdd 2 i else i.castLE (by decide : 2 ≤ 4))).image
    (fun r => (r.1.val, r.2.val))

def seedRetainedPairComplement (moving : Bool) (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) :=
  retainedPairFamily moving N Q b i \ extractedPairSet moving N Q b i

private def literalRetainedPairComplement (moving : Bool) (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) :=
  retainedPairFamily moving 1 Q b i \ extractedPairSet moving N Q b i

private def retainedPairTag (moving : Bool) (i : Fin 2) : Fin 2 := if moving then 0 else i

private theorem retainedPair_subset (moving : Bool) {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    (i : Fin 2) :
    retainedPairFamily moving N Q b i ⊆ seedPairPrimes N Q b (retainedPairTag moving i) := by
  cases moving
  · exact Finset.filter_subset _ _
  · exact seedMovingPairPrimes_subset hU.le i

private theorem retainedPair_mask_iff (moving : Bool) (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) (p : ℕ × ℕ) :
    p ∈ retainedPairFamily moving N Q b i ↔
      p ∈ retainedPairFamily moving 1 Q b i ∧ p.1.Coprime N ∧ p.2.Coprime N := by
  cases moving <;> fin_cases i <;>
    simp [retainedPairFamily, seedOrdinaryPairPrimes, seedPairPrimes, seedMovingPairPrimes,
      Finset.mem_filter, Finset.mem_product, mem_primeWindow] <;> tauto

private theorem extractedPair_subset (moving : Bool) {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (i : Fin 2) :
    extractedPairSet moving N Q b i ⊆ retainedPairFamily moving N Q b i := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  cases moving <;> fin_cases i
  all_goals exact seedFeedbackPairs_mem_window hU _ hr

private def retainedPairActualCut (moving : Bool) (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : ℝ :=
  if moving then (p.1 : ℝ) else cutoff Q b (227 / 50)

private def retainedPairNativeCut (moving : Bool) (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : ℝ :=
  min (retainedPairActualCut moving Q b p) ((Q / ((b * p.1 * p.2 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))

private def retainedPairCap (moving : Bool) (N : ℕ) (Q : ℝ) (b : ℕ) : ℕ :=
  if moving then N else ⌈cutoff Q b (227 / 50)⌉₊

def seedRetainedPairLong (moving : Bool) (N : ℕ) (Q : ℝ) (D : Finset ℕ) (X : ℝ) : ℝ :=
  seedPairAPPart (seedRetainedPairComplement moving) (retainedPairCap moving)
    (retainedPairNativeCut moving) N Q D (fun m => panModulusCutoff N X < m)

def seedExtractedPairMass (moving : Bool) (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 2,
    ∑ r ∈ seedFeedbackPairs N Q b (if moving then Fin.natAdd 2 i else i.castLE (by decide : 2 ≤ 4)),
      Theta N Q {b * r.1.val * r.2.val} (fun _ => 1)

/-- Exact mass subtraction on the original native window, never on the
unrelated full-domain count upper bound. -/
private theorem retainedPairTheta_split (moving : Bool) (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (hD : ∀ b ∈ D, 1 < Q / (b : ℝ)) :
    seedPairTheta (seedRetainedPairComplement moving) N Q D + seedExtractedPairMass moving N Q D =
      (if moving then gammaSevenEightTheta N Q D else gammaFiveSixTheta N Q D) := by
  have hfull : (if moving then gammaSevenEightTheta N Q D else gammaFiveSixTheta N Q D) =
      seedPairTheta (retainedPairFamily moving) N Q D := by cases moving <;> rfl
  rw [hfull]
  unfold seedPairTheta seedExtractedPairMass seedRetainedPairComplement
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let F := seedFeedbackPairs N Q b (if moving then Fin.natAdd 2 i else i.castLE (by decide : 2 ≤ 4))
  have himg : (∑ p ∈ extractedPairSet moving N Q b i, Theta N Q {b * p.1 * p.2} (fun _ => 1)) =
      ∑ r ∈ F, Theta N Q {b * r.1.val * r.2.val} (fun _ => 1) := by
    unfold extractedPairSet
    rw [Finset.sum_image]
    intro x _ y _ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  change (∑ p ∈ retainedPairFamily moving N Q b i \ extractedPairSet moving N Q b i,
      Theta N Q {b * p.1 * p.2} (fun _ => 1)) + (∑ r ∈ F, _) = _
  rw [← himg]
  exact Finset.sum_sdiff (extractedPair_subset moving (hD b hb) i)

/-- Pointwise native upper bound on the retained ordinary or moving pair,
using the same physical cut and native coefficient as the original window. -/
private theorem eventually_retainedPair_upper (moving : Bool) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (Q : ℝ) (b : ℕ), 0 < b → Q ≤ N →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b → ∀ (i : Fin 2) (p : ℕ × ℕ),
      p ∈ retainedPairFamily moving N Q b i →
      cleanCount N b (b * p.1 * p.2) (retainedPairActualCut moving Q b p) ≤
        (1 + epsilon) * Theta N Q {b * p.1 * p.2} (fun _ => 1) +
        nativeUpperRemainder N (b * p.1 * p.2) (retainedPairCap moving N Q b)
          (retainedPairNativeCut moving Q b p) (Q / ((b * p.1 * p.2 : ℕ) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_seedPair_native_upper epsilon hepsilon]
    with N hN4 hu
  intro he Q b hb hQN hfloor i p hp
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num)).trans_le hfloor
  have hcut := pairCutoff_floor hN hfloor
  obtain ⟨hpw, hord⟩ := Finset.mem_filter.mp (retainedPair_subset moving hU i hp)
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hpw
  obtain ⟨hp₁P, _, hlo, _⟩ := mem_primeWindow.mp hp₁
  obtain ⟨hp₂P, _, _, hhi⟩ := mem_primeWindow.mp hp₂
  have htop : (p.2 : ℝ) ≤ (Q / (b : ℝ)) ^ (25 / 61 : ℝ) := by
    have h := hhi.le
    have hj : retainedPairTag moving i = 0 ∨ retainedPairTag moving i = 1 := by omega
    rcases hj with hj | hj
    · rw [hj] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hU.le
        (show (1 / (29 / 10 : ℝ)) ≤ 25 / 61 by norm_num))
    · rw [hj] at h
      change (p.2 : ℝ) ≤ (Q / (b : ℝ)) ^ (1 / (61 / 25 : ℝ)) at h
      simpa only [show (1 / (61 / 25 : ℝ)) = 25 / 61 by norm_num] using h
  obtain ⟨hm, hmN, hR, hRN, hyfloor, hyz, hyR, hslo, hshi⟩ :=
    seed_pair_geometry (p := p) hN hb hU hQN hcut hp₁P hp₂P hlo
      (by exact_mod_cast hord.le) htop
  let m := b * p.1 * p.2
  let R := Q / (m : ℝ)
  let y := retainedPairNativeCut moving Q b p
  let y₀ := min (cutoff Q b (227 / 50)) (R ^ (1 / 2 : ℝ))
  have hmin : y₀ ≤ y := by
    cases moving
    · exact le_rfl
    · exact min_le_min hlo le_rfl
  have hy1 : 1 < y := ((Real.one_lt_rpow hNr (by norm_num [a])).trans_le hyfloor).trans_le hmin
  have hyhalf : y ≤ R ^ (1 / 2 : ℝ) := min_le_right _ _
  have hycap : y ≤ (retainedPairCap moving N Q b : ℝ) := by
    cases moving
    · exact hyz.trans (Nat.le_ceil _)
    · have hpm : p.1 ≤ m := (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_right _ hp₂P.pos)
      change min (p.1 : ℝ) (R ^ (1 / 2 : ℝ)) ≤ (N : ℝ)
      exact (min_le_left _ _).trans (by exact_mod_cast hpm.trans hmN)
  have hslow : 2 ≤ Real.log R / Real.log y := by
    have hh := Real.log_le_log (zero_lt_one.trans hy1) hyhalf
    rw [Real.log_rpow (zero_lt_one.trans hR)] at hh
    exact (le_div_iff₀ (Real.log_pos hy1)).mpr (by linarith only [hh])
  have hshigh : Real.log R / Real.log y ≤ 3 := by
    have hy₀ : 1 < y₀ := (Real.one_lt_rpow hNr (by norm_num [a])).trans_le hyfloor
    have hh := (div_le_iff₀ (Real.log_pos hy₀)).mp hshi
    have hlog := Real.log_le_log (zero_lt_one.trans hy₀) hmin
    exact (div_le_iff₀ (Real.log_pos hy1)).mpr (by linarith only [hh, hlog])
  have hcount : cleanCount N b m (retainedPairActualCut moving Q b p) ≤
      (sieveCount N m (m * N) y : ℝ) := by
    have hc := cleanCount_le_literalCount_of_cutoff_le (B := b) (D := m) hN4 he
      (show y ≤ retainedPairActualCut moving Q b p from min_le_left _ _)
    refine hc.trans ?_
    unfold literalCount literalCarrier sieveCount
    exact_mod_cast (Finset.card_le_card (by
      intro r hr
      obtain ⟨h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃, fun q hq _ => h₄ q hq (Nat.coprime_one_right _)⟩ :
      sieveCarrier N m 1 y ⊆ sieveCarrier N m (m * N) y))
  exact hcount.trans (hu he Q m (retainedPairCap moving N Q b) y hm hmN hR hRN
    (hyfloor.trans hmin) hycap (hyhalf.trans (Real.rpow_le_self_of_one_le hR.le (by norm_num)))
    hslow hshigh)

/-- The centre exceptions are paid on the real six-prime labels, including
the non-coprime marks omitted from the native AP family. -/
private theorem retainedPair_centre_le {N : ℕ} {Q : ℝ} {E : ℕ × ℕ → Prop}
    (hN : 4 ≤ N) (he : Even N) (moving : Bool) (S : Finset Four)
    (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hfloor : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t) :
    (∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ (literalRetainedPairComplement moving N Q (fullPrefix t) i).filter
      (fun p => ¬ (fullPrefix t * p.1 * p.2).Coprime N),
      cleanCount N (fullPrefix t) (fullPrefix t * p.1 * p.2)
        (retainedPairActualCut moving Q (fullPrefix t) p)) ≤
      ((2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6 : ℕ) : ℝ) * N.primeFactors.card := by
  let A : Finset PairLabel := S.sigma fun t => (Finset.univ : Finset (Fin 2)).sigma fun i =>
    literalRetainedPairComplement moving N Q (fullPrefix t) i
  let L := A.filter (fun j => ¬ (pairModulus j).Coprime N)
  let R := N.primeFactors.filter (fun r => r < N)
  let C (j : PairLabel) := cleanCount N (fullPrefix j.1) (pairModulus j)
    (retainedPairActualCut moving Q (fullPrefix j.1) j.2.2)
  let M : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hf (j : PairLabel) (hj : j ∈ A) (k : Fin 6) :
      (pairSlot j k).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (pairSlot j k : ℝ) := by
    obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp hj
    have hp := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hrest).2).1
    have hU : 1 < Q / (fullPrefix j.1 : ℝ) :=
      (Real.one_lt_rpow hNr (by norm_num)).trans_le (hfloor j.1 ht)
    obtain ⟨hp, ho⟩ := Finset.mem_filter.mp (retainedPair_subset moving hU j.2.1 hp)
    obtain ⟨hs, hl⟩ := Finset.mem_product.mp hp
    obtain ⟨hsp, _, hsl, _⟩ := mem_primeWindow.mp hs
    obtain ⟨hlp, _, _, _⟩ := mem_primeWindow.mp hl
    have hz := (pairCutoff_floor hN1 (hfloor j.1 ht)).trans hsl
    have hslots (i : Fin 4) : (slots j.1 i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (slots j.1 i : ℝ) :=
      ⟨slots_prime (hS ht) i, (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [a])).trans
        (joint_slot_floor hN1 (hS ht) i)⟩
    fin_cases k
    · exact hslots 0
    · exact hslots 1
    · exact hslots 2
    · exact hslots 3
    · exact ⟨hsp, hz⟩
    · exact ⟨hlp, hz.trans (by exact_mod_cast ho.le)⟩
  have hterm (j : PairLabel) (hj : j ∈ L) : C j ≤
      ∑ r ∈ R, if pairModulus j ∣ N - r then (1 : ℝ) else 0 := by
    obtain ⟨l, hl, hld, hlN⟩ := Nat.Prime.not_coprime_iff_dvd.mp (Finset.mem_filter.mp hj).2
    rw [← Finset.sum_filter]
    unfold C cleanCount
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card (fun r hr => by
      obtain ⟨hrN, hprime, hrdiv, _⟩ := (mem_literalCarrier_iff hN he).mp (Finset.mem_filter.mp hr).1
      have hlr := Nat.dvd_sub hlN (hld.trans hrdiv)
      rw [show N - (N - r) = r by omega] at hlr
      have hrl : l = r := ((Nat.dvd_prime hprime).mp hlr).resolve_left hl.ne_one
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hprime, hrl ▸ hlN, by omega⟩, hrN⟩, hrdiv⟩))
  have hsum : (∑ j ∈ L, C j) ≤ (M : ℝ) * N.primeFactors.card := by
    calc
      _ ≤ ∑ j ∈ L, ∑ r ∈ R, if pairModulus j ∣ N - r then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
      _ = ∑ r ∈ R, ∑ j ∈ L, if pairModulus j ∣ N - r then (1 : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ _r ∈ R, (M : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (prime_prefix_count_le (rank := 6) (eta := a / (227 / 50)) hN1
          (Nat.sub_pos_of_lt (Finset.mem_filter.mp hr).2) (Nat.sub_le N r) (by norm_num [a])
          (L.filter (fun j => pairModulus j ∣ N - r)) pairModulus (fun j => j.2.1) pairSlot
          pairModulus_eq_prod (fun _ _ _ _ htag hslot => pairLabel_eq_of_tag_slot htag hslot)
          (fun j hj => hf j ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1))
          (fun j hj => (Finset.mem_filter.mp hj).2) : _ ≤ M)
      _ ≤ _ := by
        have hcard : R.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcardR : (R.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast hcard
        calc
          _ ≤ (N.primeFactors.card : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hcardR (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M)
          _ = _ := mul_comm _ _
  change (∑ j ∈ A.filter (fun j => ¬ (pairModulus j).Coprime N), C j) ≤ _ at hsum
  rw [Finset.sum_filter] at hsum
  simp only [A, Finset.sum_sigma, C, pairModulus] at hsum
  simp only [Finset.sum_filter]
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hc : (fullPrefix t * p.1 * p.2).Coprime N <;> simp [hc]

/-- Actual retained positive-pair estimate with the extracted mass subtracted,
the original native long coefficient on the complement and the centre and
classical short errors paid separately. Applies to Γ5+6 ordinary or Γ7+8
moving, without changing either actual family. -/
theorem exists_cell_retainedPair_remainder_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (moving : Bool) (epsilon integralError reserve : ℝ)
    (hepsilon : 0 < epsilon) (hi : 0 < integralError) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ literalRetainedPairComplement moving N Q (fullPrefix t) i,
        cleanCount N (fullPrefix t) (fullPrefix t * p.1 * p.2)
          (retainedPairActualCut moving Q (fullPrefix t) p)) ≤
      (1 + epsilon) * (((∑ i : Fin 2, if moving then manuscriptWSeedMovingPairIntegral i
        else manuscriptWSeedOrdinaryPairIntegral i) + integralError) * Theta N Q D (fun _ => 1)
        - seedExtractedPairMass moving N Q D) + seedRetainedPairLong moving N Q D X +
        reserve * singularNormalization N := by
  intro B p level hshort
  have ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  obtain ⟨X, hX, hshortPaid⟩ := exists_cell_seedPair_short_paid E heta j hordinary
    (seedRetainedPairComplement moving) (retainedPairCap moving) (retainedPairNativeCut moving)
    (retainedPairTag moving) (fun _ _ _ hU i => Finset.sdiff_subset.trans (retainedPair_subset moving hU i))
    (reserve / 2) (half_pos hreserve) hshort
  let M : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6
  have hcentre := eventually_powerLog_le_singularNormalization
    ((M : ℝ) / Real.log 2) 0 1 (by norm_num) (reserve / 2) (half_pos hreserve)

  have hmean : ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (if moving then gammaSevenEightTheta N Q D else gammaFiveSixTheta N Q D) ≤
        ((∑ i : Fin 2, if moving then manuscriptWSeedMovingPairIntegral i
          else manuscriptWSeedOrdinaryPairIntegral i) + integralError) * Theta N Q D (fun _ => 1) := by
    cases moving
    · exact eventually_cell_gammaFiveSixTheta_upper E heta j hordinary integralError hi hshort
    · exact eventually_cell_gammaSevenEightTheta_upper E heta j hordinary integralError hi hshort
  refine ⟨X, hX, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_retainedPair_upper moving epsilon hepsilon,
    hmean, hcentre, hshortPaid] with N hN4 hu hmean hc hshortPaid
  intro he Q S D
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  have hf (t : Four) (ht : t ∈ S) := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU (t : Four) (ht : t ∈ S) : 1 < Q / (fullPrefix t : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (hf t ht)
  have hD (b : ℕ) (hb : b ∈ D) : 1 < Q / (b : ℝ) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact hU t ht
  let C (b : ℕ) (p : ℕ × ℕ) := cleanCount N b (b * p.1 * p.2) (retainedPairActualCut moving Q b p)
  let L (b : ℕ) (i : Fin 2) := literalRetainedPairComplement moving N Q b i
  let P := seedRetainedPairComplement moving
  let bad := ∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ (L (fullPrefix t) i).filter
    (fun p => ¬ (fullPrefix t * p.1 * p.2).Coprime N), C (fullPrefix t) p
  have hsplit (t : Four) (ht : t ∈ S) (i : Fin 2) :
      (L (fullPrefix t) i).filter (fun p => (fullPrefix t * p.1 * p.2).Coprime N) =
        P N Q (fullPrefix t) i := by
    ext p
    simp only [L, P, literalRetainedPairComplement, seedRetainedPairComplement, Finset.mem_filter,
      Finset.mem_sdiff]
    rw [retainedPair_mask_iff moving N Q (fullPrefix t) i p]
    have hbc : (fullPrefix t).Coprime N := subproduct_coprime_target (hS ht) Finset.univ
    simp only [Nat.coprime_mul_iff_left]
    tauto
  have hcount : (∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ L (fullPrefix t) i, C (fullPrefix t) p) =
      (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ P N Q b i, C b p) + bad := by
    rw [show (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ P N Q b i, C b p) =
        ∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ P N Q (fullPrefix t) i, C (fullPrefix t) p from
      Finset.sum_image huniq]
    unfold bad
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro i _
    rw [← hsplit t ht i]
    exact (Finset.sum_filter_add_sum_filter_not (s := L (fullPrefix t) i)
      (p := fun p => (fullPrefix t * p.1 * p.2).Coprime N) (C (fullPrefix t))).symm
  have hbad : bad ≤ reserve / 2 * singularNormalization N := by
    have h0 := retainedPair_centre_le hN4 he moving S hS hf
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hcard := (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N (by omega : 0 < N))
    refine h0.trans ((mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg M)).trans ?_)
    calc
      _ = ((M : ℝ) / Real.log 2) * Real.log N := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hc
  have hnative : (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ P N Q b i, C b p) ≤
      (1 + epsilon) * seedPairTheta P N Q D +
        seedPairAPPart P (retainedPairCap moving) (retainedPairNativeCut moving) N Q D (fun _ => True) := by
    simp only [seedPairTheta, seedPairAPPart, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hbpos : 0 < fullPrefix t := Finset.prod_pos (fun k _ => (slots_prime (hS ht) k).pos)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_sdiff.mp hp).1
    have hcop := (retainedPair_mask_iff moving N Q (fullPrefix t) i p).mp hp'
    have hm : (fullPrefix t * p.1 * p.2).Coprime N :=
      ((subproduct_coprime_target (hS ht) Finset.univ).mul_left hcop.2.1).mul_left hcop.2.2
    rw [manuscriptNativePairAPPart_all, if_pos hm]
    exact hu he Q (fullPrefix t) hbpos hQN (hf t ht) i p hp'
  have happ := seedPairAPPart_split P (retainedPairCap moving) (retainedPairNativeCut moving) N Q D
    (panModulusCutoff N X)
  rw [happ] at hnative
  have hsplitTheta := retainedPairTheta_split moving N Q D hD
  have hT : seedPairTheta P N Q D ≤
      ((∑ i : Fin 2, if moving then manuscriptWSeedMovingPairIntegral i else manuscriptWSeedOrdinaryPairIntegral i)
        + integralError) * Theta N Q D (fun _ => 1) - seedExtractedPairMass moving N Q D := by
    apply le_sub_iff_add_le.mpr
    exact hsplitTheta.trans_le hmean
  have hT' := mul_le_mul_of_nonneg_left hT (by linarith only [hepsilon] : 0 ≤ 1 + epsilon)
  change |seedPairAPPart P (retainedPairCap moving) (retainedPairNativeCut moving) N Q D
    (fun m => m ≤ panModulusCutoff N X)| ≤ reserve / 2 * singularNormalization N at hshortPaid
  change _ ≤ (1 + epsilon) * _ + seedRetainedPairLong moving N Q D X + _
  rw [hcount]
  unfold seedRetainedPairLong
  linarith only [hnative, hbad, hT', (abs_le.mp hshortPaid).2]


/-- The original cleaned corner is kept separate from the ordinary
pair mass; its equality face is included. -/
def seedCleanCornerCount (N : ℕ) (Q : ℝ) (b : ℕ) : ℝ :=
  ∑ p ∈ seedCornerPairPrimes 1 Q b, cleanCount N b (b * p.1 * p.2) (cutoff Q b (227 / 50))

/-- The strict open ordinary count embeds in the inclusive native
window. Subtract the exact extracted count on both sides, preserving
the independent corner, not an estimate for the extracted count. -/
private theorem ordinary_remainder_le_retained {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (i : Fin 2) :
    ordinaryRemainder N Q b i ≤
      (∑ p ∈ literalRetainedPairComplement false N Q b i,
        cleanCount N b (b * p.1 * p.2) (cutoff Q b (227 / 50))) +
      if i = 0 then seedCleanCornerCount N Q b else 0 := by
  let z := cutoff Q b (227 / 50)
  let u := cutoff Q b ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i)
  let v := cutoff Q b ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i)
  let w := cutoff Q b ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)
  let F := seedFeedbackPairs N Q b (i.castLE (by decide : 2 ≤ 4))
  let C (p : ℕ × ℕ) := cleanCount N b (b * p.1 * p.2) z
  let A := (ordinaryDomain Q b i).image Prod.swap
  have hA : A ⊆ seedPairPrimes 1 Q b i := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hw, ho, _, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨ha, hb'⟩ := Finset.mem_product.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', ha⟩, ho⟩
  have hcount : manuscriptPair N b z u v w = ∑ p ∈ A, C p := by
    rw [Finset.sum_image]
    · simp only [manuscriptPair, ordinaryDomain, C, Finset.sum_filter, Finset.sum_product]
      rfl
    · intro x _ y _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hupper : manuscriptPair N b z u v w ≤ ∑ p ∈ seedPairPrimes 1 Q b i, C p := by
    rw [hcount]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun p _ _ => by unfold C cleanCount; positivity)
  have hsplit : (∑ p ∈ seedPairPrimes 1 Q b i, C p) =
      (∑ p ∈ retainedPairFamily false 1 Q b i, C p) +
        if i = 0 then seedCleanCornerCount N Q b else 0 := by
    fin_cases i
    · change (∑ p ∈ seedPairPrimes 1 Q b 0, C p) =
          (∑ p ∈ retainedPairFamily false 1 Q b 0, C p) +
          if (0 : Fin 2) = 0 then seedCleanCornerCount N Q b else 0
      simp only [retainedPairFamily, Bool.false_eq_true, if_false, if_true,
        seedOrdinaryPairPrimes, seedCleanCornerCount, seedCornerPairPrimes]
      simp only [ne_eq, not_true_eq_false, false_or, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hw : (p.1 : ℝ)^2 * p.2 < Q / b
      · simp [hw, not_le_of_gt hw, C, z]
      · simp [hw, le_of_not_gt hw, C, z]
    · change (∑ p ∈ seedPairPrimes 1 Q b 1, C p) =
          (∑ p ∈ retainedPairFamily false 1 Q b 1, C p) +
          if (1 : Fin 2) = 0 then seedCleanCornerCount N Q b else 0
      simp [retainedPairFamily, seedOrdinaryPairPrimes]
  have hsub : extractedPairSet false N Q b i ⊆ retainedPairFamily false 1 Q b i := by
    intro p hp
    exact ((retainedPair_mask_iff false N Q b i p).mp (extractedPair_subset false hU i hp)).1
  have himg : (∑ p ∈ extractedPairSet false N Q b i, C p) =
      ∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) z := by
    unfold extractedPairSet
    rw [Finset.sum_image] <;> first | rfl | (intro r _ s _ h; exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  have hsum := Finset.sum_sdiff (f := C) hsub
  have h := ordinary_count_split (N := N) hU i
  change manuscriptPair N b z u v w =
      (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) z) + ordinaryRemainder N Q b i at h
  rw [hsplit, ← hsum, himg, h] at hupper
  change ordinaryRemainder N Q b i ≤ (∑ p ∈ literalRetainedPairComplement false N Q b i, C p) + _
  exact (by
    change ordinaryRemainder N Q b i ≤ (∑ p ∈ retainedPairFamily false 1 Q b i \ extractedPairSet false N Q b i, C p) + _
    linarith only [hupper])

/-- The original strict Γ7/Γ8 words lie in the existing moving pair
window, with the smaller prime as the cutoff. -/
private theorem moving_remainder_le_retained {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (i : Fin 2) :
    movingRemainder N Q b i ≤
      ∑ p ∈ literalRetainedPairComplement true N Q b i,
        cleanCount N b (b * p.1 * p.2) (p.1 : ℝ) := by
  let z₀ := cutoff Q b (227 / 50)
  let z₁ := cutoff Q b (353 / 100)
  let z₂ := cutoff Q b (29 / 10)
  let z₃ := cutoff Q b (61 / 25)
  let z₄ := cutoff Q b (11 / 5)
  let A := manuscriptTuples z₀ z₁ z₂ z₃ z₄ (7+i.val)
  let W := retainedPairFamily true 1 Q b i
  let F := seedFeedbackPairs N Q b (Fin.natAdd 2 i)
  let word : (ℕ × ℕ) ↪ List ℕ :=
    ⟨fun p => [p.1, p.2], fun p q h => by
      simp only [List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2⟩
  let C (p : ℕ × ℕ) := cleanCount N b (b * p.1 * p.2) (p.1 : ℝ)
  let f (l : List ℕ) := cleanCount N b (b * l.prod) (l.getD (l.length-2) 0)
  have hA : A ⊆ W.map word := by
    intro l hl
    obtain ⟨hraw, hbox⟩ := Finset.mem_filter.mp hl
    have hlen : (manuscriptBox (7 + i.val)).length = 2 := by fin_cases i <;> rfl
    rw [hlen, secondFunctionalMother_tuple_mem] at hraw
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hraw.1
    have hp := (mem_primeWindow.mp (hraw.2.2 p (by simp))).1
    have hq := (mem_primeWindow.mp (hraw.2.2 q (by simp))).1
    have hord : p < q := List.pairwise_pair.mp hraw.2.1
    have hm : (p,q) ∈ W := by
      fin_cases i
      · change List.Forall₂ (fun (r : ℕ) (I : ℕ × ℕ) =>
          if (7:ℕ) ≤ 8 then
            edge z₀ z₁ z₂ z₃ z₄ I.1 < (r : ℝ) ∧ (r : ℝ) < edge z₀ z₁ z₂ z₃ z₄ (I.2+1)
          else _ ) [p,q] [(0,0),(0,0)] at hbox
        have hh : (z₀ < (p : ℝ) ∧ (p : ℝ) < z₁) ∧
            (z₀ < (q : ℝ) ∧ (q : ℝ) < z₁) := by
          simpa [edge] using hbox
        change (p,q) ∈ (primeWindow 1 z₀ z₁ ×ˢ primeWindow 1 z₀ z₁).filter (fun r => r.1 < r.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hh.1.1.le, hh.1.2⟩,
            mem_primeWindow.mpr ⟨hq, Nat.coprime_one_right _, hh.2.1.le, hh.2.2⟩⟩, hord⟩
      · change List.Forall₂ (fun (r : ℕ) (I : ℕ × ℕ) =>
          if (8:ℕ) ≤ 8 then
            edge z₀ z₁ z₂ z₃ z₄ I.1 < (r : ℝ) ∧ (r : ℝ) < edge z₀ z₁ z₂ z₃ z₄ (I.2+1)
          else _ ) [p,q] [(0,0),(1,1)] at hbox
        have hh : (z₀ < (p : ℝ) ∧ (p : ℝ) < z₁) ∧
            (z₁ < (q : ℝ) ∧ (q : ℝ) < z₂) := by
          simpa [edge] using hbox
        change (p,q) ∈ (primeWindow 1 z₀ z₁ ×ˢ primeWindow 1 z₁ z₂).filter (fun r => r.1 < r.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hh.1.1.le, hh.1.2⟩,
            mem_primeWindow.mpr ⟨hq, Nat.coprime_one_right _, hh.2.1.le, hh.2.2⟩⟩, hord⟩
    exact Finset.mem_map.mpr ⟨(p,q), hm, rfl⟩
  have hwhole : manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ (7+i.val) ≤ ∑ p ∈ W, C p := by
    calc
      _ = ∑ l ∈ A, f l := rfl
      _ ≤ ∑ l ∈ W.map word, f l :=
        Finset.sum_le_sum_of_subset_of_nonneg hA (fun l _ _ => by unfold f cleanCount; positivity)
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro p _
        change cleanCount N b (b * [p.1,p.2].prod)
          (([p.1,p.2].getD ([p.1,p.2].length-2) 0 : ℕ) : ℝ) = _
        simp [C, mul_assoc]
  have hsub : extractedPairSet true N Q b i ⊆ W := by
    intro p hp
    exact ((retainedPair_mask_iff true N Q b i p).mp (extractedPair_subset true hU i hp)).1
  have himg : (∑ p ∈ extractedPairSet true N Q b i, C p) =
      ∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ) := by
    unfold extractedPairSet
    rw [Finset.sum_image] <;> first | rfl | (intro r _ s _ h; exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  have hsum := Finset.sum_sdiff (f := C) hsub
  have hh := moving_count_split (N := N) hU i
  change manuscriptGamma N b z₀ z₁ z₂ z₃ z₄ (7+i.val) =
      (∑ r ∈ F, cleanCount N b (b * r.1.val * r.2.val) (r.1.val : ℝ)) + movingRemainder N Q b i at hh
  rw [← hsum, himg, hh] at hwhole
  change movingRemainder N Q b i ≤ ∑ p ∈ W \ extractedPairSet true N Q b i, C p
  linarith only [hwhole]

/-- On the exact original cleaned positive feedback remainders, pay
the same retained native pair cost. The separate Γ5 corner remains
visible; no signed or nonordinary occurrence has been dropped. -/
theorem exists_cell_positive_feedback_remainders_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (moving : Bool) (epsilon integralError reserve : ℝ)
    (hepsilon : 0 < epsilon) (hi : 0 < integralError) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, ∑ i : Fin 2, if moving then movingRemainder N Q (fullPrefix t) i
          else ordinaryRemainder N Q (fullPrefix t) i) ≤
      (1 + epsilon) * (((∑ i : Fin 2, if moving then manuscriptWSeedMovingPairIntegral i
        else manuscriptWSeedOrdinaryPairIntegral i) + integralError) * Theta N Q D (fun _ => 1)
        - seedExtractedPairMass moving N Q D) + seedRetainedPairLong moving N Q D X +
        reserve * singularNormalization N +
        (if moving then 0 else ∑ t ∈ S, seedCleanCornerCount N Q (fullPrefix t)) := by
  intro B p level hshort
  obtain ⟨X,hX,hbound⟩ := exists_cell_retainedPair_remainder_upper E heta j hordinary moving
    epsilon integralError reserve hepsilon hi hreserve hshort
  refine ⟨X,hX,?_⟩
  have hprofile := (cell_level_bounds heta j hordinary).1
  filter_upwards [hbound, eventually_ge_atTop (4 : ℕ)] with N hbound hN4
  intro he Q S D
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hU (t : Four) (ht : t ∈ S) : 1 < Q / (fullPrefix t : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (cell_row_bounds hN E heta j ht hprofile hshort).1
  cases moving
  · have hh := hbound he
    simp only [Bool.false_eq_true, if_false] at hh ⊢
    change (∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ literalRetainedPairComplement false N Q (fullPrefix t) i,
      cleanCount N (fullPrefix t) (fullPrefix t * p.1 * p.2) (cutoff Q (fullPrefix t) (227 / 50))) ≤ _ at hh
    have h1 : (∑ t ∈ S, ∑ i : Fin 2, ordinaryRemainder N Q (fullPrefix t) i) ≤
        (∑ t ∈ S, ∑ i : Fin 2, ∑ p ∈ literalRetainedPairComplement false N Q (fullPrefix t) i,
          cleanCount N (fullPrefix t) (fullPrefix t * p.1 * p.2) (cutoff Q (fullPrefix t) (227 / 50))) +
        ∑ t ∈ S, seedCleanCornerCount N Q (fullPrefix t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t ht
      have h0 := ordinary_remainder_le_retained (N := N) (hU t ht) 0
      have h1 := ordinary_remainder_le_retained (N := N) (hU t ht) 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp at h0 h1
      linarith only [h0, h1]
    exact h1.trans (add_le_add hh le_rfl)
  · have hsum := Finset.sum_le_sum (s := S) (fun t ht =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun i _ =>
        moving_remainder_le_retained (N := N) (hU t ht) i))
    simp only [if_true, add_zero] at hbound ⊢
    exact hsum.trans (hbound he)

open P2EnhancedSingletonSignedAP (singletonRetainEven singletonCommonBetaRemainder
  exists_singleton_common_beta_log_child_lower common_beta_short_marked_singleton_log_saving_on_windows)
open P2EnhancedSingletonBaseIntegral (childArg singletonBase singleton_prime_multiplier)
open P2EnhancedNegativeSingletonBase (atomTheta_insertion native_singleton_le_clean_at_cutoffs
  exists_singleton_trim_theta_budget)
open P2EnhancedSingletonNativeLower (atomTheta)

/-- The actual retained negative outer cutoff, with the original Buchstab
comparison exactly on the selected parent primes. -/
def seedSingletonFeedbackCut (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) (p : ℕ) : ℝ :=
  if p ∈ (singletonParents N Q b j).map Fin.valEmbedding then cutoff Q (b * p) (16 / 5)
  else cutoff Q b (227 / 50)

private theorem selectedSingleton_data {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    {j : Fin 3} {r : Fin (N + 1)} (hr : r ∈ singletonParents N Q b j) :
    r.val ∈ primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)) ∧
    Real.log (r.val : ℝ) / Real.log (Q / b) ∈ Set.Ioo a0 (P2EnhancedSeedSingletonPrimitive.cap j) ∧
    childArg (Q / b) (227 / 50) r.val ≤ 16 / 5 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
  have hm := (Finset.mem_filter.mp hp).2
  obtain ⟨hw, _, hg⟩ := seedFeedbackSingles_mem_windows hU j hp
  exact ⟨hw, hm.2.2.1, hg⟩

/-- No eligible inner prime is lost by the finite indexing of a selected
outer prime. This is the original coprime inner window, including its
moving lower endpoint. -/
private theorem singletonSeconds_eq_window {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    (j : Fin 3) {r : Fin (N + 1)} (hr : r ∈ singletonParents N Q b j) :
    singletonSeconds N Q b j r =
      primeWindow (N * (b * r.val)) (cutoff Q (b * r.val) (16 / 5)) (cutoff Q b (227 / 50)) := by
  obtain ⟨hrwin, hu, _⟩ := selectedSingleton_data hU hr
  have hrP := (mem_primeWindow.mp hrwin).1
  have hrC := (mem_primeWindow.mp hrwin).2.1
  ext s
  constructor
  · intro hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hk, hk₁⟩ := Finset.mem_filter.mp hk
    have hw := mem_primeWindow.mp (seedFeedbackSingles_mem_windows hU j hk).2.1
    have hc := ((Finset.mem_filter.mp hk).2).2.1.2
    rw [hk₁] at hc hw
    exact mem_primeWindow.mpr ⟨hw.1, hc, hw.2.2⟩
  · intro hs
    obtain ⟨hsP, hsC, hsLo, hsHi⟩ := mem_primeWindow.mp hs
    have hU0 := zero_lt_one.trans hU
    have hlog := Real.log_pos hU
    have hr0 : (0 : ℝ) < r.val := Nat.cast_pos.mpr hrP.pos
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hsP.pos
    let u := Real.log (r.val : ℝ) / Real.log (Q / (b : ℝ))
    let v := Real.log (s : ℝ) / Real.log (Q / (b : ℝ))
    have hvHi : v < a0 := by
      change (s : ℝ) < (Q / (b : ℝ)) ^ (1 / (227 / 50 : ℝ)) at hsHi
      have h := Real.log_lt_log hs0 hsHi
      rw [Real.log_rpow hU0] at h
      apply (div_lt_iff₀ hlog).mpr
      exact (show (1 / (227 / 50) : ℝ) = a0 by norm_num [a0]) ▸ h
    have hsLt : s < r.val := by
      have h := (div_lt_div_iff_of_pos_right hlog).mp (hvHi.trans hu.1)
      exact_mod_cast (Real.log_lt_log_iff hs0 hr0).mp h
    let sFin : Fin (N + 1) := ⟨s, hsLt.trans r.isLt⟩
    have hvLo : (1 - u) / (16 / 5) ≤ v := by
      change (Q / ((b * r.val : ℕ) : ℝ)) ^ (1 / (16 / 5 : ℝ)) ≤ (s : ℝ) at hsLo
      rw [Nat.cast_mul, ← div_div] at hsLo
      have h := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hU0 hr0) _) hsLo
      rw [Real.log_rpow (div_pos hU0 hr0), Real.log_div hU0.ne' hr0.ne'] at h
      apply (le_div_iff₀ hlog).mpr
      have huLog : u * Real.log (Q / (b : ℝ)) = Real.log (r.val : ℝ) :=
        div_mul_cancel₀ _ hlog.ne'
      linarith only [h, huLog]
    have hpair : (r, sFin) ∈ seedFeedbackSingles N Q b j := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨hrP, by simpa only [Nat.mul_comm b N] using hrC⟩,
        ⟨hsP, hsC⟩, hu, hvLo, hvHi⟩
    exact Finset.mem_image.mpr ⟨(r, sFin), Finset.mem_filter.mpr ⟨hpair, rfl⟩, rfl⟩

/-- Native lower-sieve scale at either original outer cutoff.
The original fixed cutoff and the lowered selected cutoff both have
argument in [2,4]. -/
private theorem singleton_outer_geometry {N b : ℕ} {Q : ℝ}
    (hN : 1 < N) (hb : 0 < b) (hQN : Q ≤ N)
    (hUfloor : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b)
    (j : Fin 3) {p : ℕ}
    (hp : p ∈ primeWindow 1 (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j))) :
    let d := b * p
    let R := Q / (d : ℝ)
    let z := cutoff Q b (227 / 50)
    let g := childArg (Q / b) (227 / 50) p
    let s := if p ∈ (singletonParents N Q b j).map Fin.valEmbedding then (16 / 5 : ℝ) else g
    let y := seedSingletonFeedbackCut N Q b j p
    0 < d ∧ d ≤ N ∧ 1 < R ∧ R ≤ N ∧
      2 ≤ g ∧ g ≤ 4 ∧ 2 ≤ s ∧ s ≤ 4 ∧ g ≤ s ∧
      (N : ℝ) ^ (a / (2 * (227 / 50))) ≤ y ∧ y ≤ z ∧ z ≤ R ∧
      s = Real.log R / Real.log y ∧ z = R ^ (1 / g) ∧ y = R ^ (1 / s) := by
  intro d R z g s y
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  let U := Q / (b : ℝ)
  have hU : 1 < U := (Real.one_lt_rpow hNr (by norm_num)).trans_le hUfloor
  have hU0 := zero_lt_one.trans hU
  have hzN := pairCutoff_floor hN hUfloor
  obtain ⟨hpp, _, hpl, hph⟩ := mem_primeWindow.mp hp
  have hj : 2 ≤ singletonArgs j ∧ singletonArgs j ≤ 227 / 50 ∧
      2 ≤ (227 / 50 : ℝ) * (1 - 1 / singletonArgs j) := by fin_cases j <;> norm_num [singletonArgs]
  have hg : 2 ≤ g ∧ g ≤ 4 :=
    P2EnhancedSingletonBaseIntegral.child_arg_bounds hU hj.1 hj.2.1 (by norm_num) hj.2.2 hp
  have hd : 0 < d := Nat.mul_pos hb hpp.pos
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
  have hs : 2 ≤ s ∧ s ≤ 4 ∧ g ≤ s := by
    by_cases hm : p ∈ (singletonParents N Q b j).map Fin.valEmbedding
    · obtain ⟨r, hr, hrp⟩ := Finset.mem_map.mp hm
      have hh := (selectedSingleton_data hU hr).2.2
      change r.val = p at hrp
      rw [hrp] at hh
      simp only [s, if_pos hm]
      exact ⟨by norm_num, by norm_num, hh⟩
    · simp only [s, if_neg hm]
      exact ⟨hg.1, hg.2, le_rfl⟩
  have hy : y = R ^ (1 / s) := by
    by_cases hm : p ∈ (singletonParents N Q b j).map Fin.valEmbedding
    · simp only [y, seedSingletonFeedbackCut, s, if_pos hm]
      rfl
    · simpa only [y, seedSingletonFeedbackCut, s, if_neg hm] using hzPow
  have hyz : y ≤ z := by
    rw [hy, hzPow]
    exact Real.rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by linarith only [hg.1]) hs.2.2)
  have hzR : z ≤ R := by
    rw [hzPow]
    exact Real.rpow_le_self_of_one_le hR.le (by
      apply (div_le_iff₀ (by linarith only [hg.1])).mpr
      linarith only [hg.1])
  have hyLow : (N : ℝ) ^ (a / (2 * (227 / 50))) ≤ y := by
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
        ring
      _ ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hzN (by norm_num)
      _ ≤ _ := by
        rw [hyPow]
        exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hU.le (by norm_num)) hhalf
  have harg : s = Real.log R / Real.log y := by
    rw [hy, Real.log_rpow hR0]
    field_simp [(Real.log_pos hR).ne', (by linarith only [hs.1] : s ≠ 0)]
  exact ⟨hd, hdN, hR, hRN, hg.1, hg.2, hs.1, hs.2.1, hs.2.2, hyLow, hyz, hzR, harg, hzPow, hy⟩

/-- The actual feedback fibre mass at a marked outer prime. -/
def seedSingletonFibreMass (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) (p : ℕ) : ℝ :=
  if p ∈ (singletonParents N Q b j).map Fin.valEmbedding then
    ∑ s ∈ primeWindow (N * (b * p)) (cutoff Q (b * p) (16 / 5)) (cutoff Q b (227 / 50)),
      Theta N Q {b * p * s} (fun _ => 1)
  else 0

/-- Reuse the original uniform prime-coefficient logarithmic integral;
the increase of the ordinary lower main term pays the actual inner mass. -/
private theorem eventually_seedSingleton_fibre_le (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (Q : ℝ) (b : ℕ), 0 < b → Q ≤ N →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b → ∀ (j : Fin 3) (p : ℕ),
      p ∈ (singletonParents N Q b j).map Fin.valEmbedding →
      let g := childArg (Q / b) (227 / 50) p
      seedSingletonFibreMass N Q b j p ≤
        (Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon) * Theta N Q {b * p} (fun _ => 1) := by
  obtain ⟨R₀, hR₀, hsum⟩ := primeCoefficient_source_log_uniform (B := 1) zero_le_one hepsilon
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (a / (227 / 50))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop R₀), eventually_ge_atTop (4 : ℕ)] with N hlarge hN4
  intro he Q b hb hQN hfloor j p hp g
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num)).trans_le hfloor
  obtain ⟨r, hr, hrp⟩ := Finset.mem_map.mp hp
  change r.val = p at hrp
  obtain ⟨hwin, _, hgHi⟩ := selectedSingleton_data hU hr
  rw [hrp] at hwin hgHi
  obtain ⟨hpp, _, hpl, hph⟩ := mem_primeWindow.mp hwin
  have hpwin := mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right p, hpl, hph⟩
  obtain ⟨hd, hdN, hR, hRN, hgLo, _, _, _, _, _, _, hzR, _, hz, _⟩ :=
    singleton_outer_geometry hN hb hQN hfloor j hpwin
  let d := b * p
  let R := Q / (d : ℝ)
  let z := cutoff Q b (227 / 50)
  have hRlarge : R₀ ≤ R := hlarge.trans ((pairCutoff_floor hN hfloor).trans hzR)
  have hquad := hsum R hRlarge (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (by simp)
    g (16 / 5) hgLo hgHi (by norm_num)
  have hquad' := (abs_le.mp hquad).2
  rw [show (16 / 5 : ℝ) - 1 = 11 / 5 by norm_num] at hquad'
  simp_rw [one_div] at hquad'
  rw [integral_inv_of_pos (show 0 < g - 1 by linarith only [hgLo])
    (by norm_num : (0 : ℝ) < 11 / 5)] at hquad'
  let F := primeWindow (N * d) (cutoff Q d (16 / 5)) z
  have hsub : F ⊆ primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) z := by
    intro s hs
    obtain ⟨hsp, _, hlo, hhi⟩ := mem_primeWindow.mp hs
    exact mem_primeWindow.mpr ⟨hsp, Nat.coprime_one_right _, hlo, hhi⟩
  have hnon (s : ℕ) (hs : s ∈ primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) z) :
      0 ≤ wuPrimeCoefficientWeight (fun _ => 1) R s := by
    have hsp := (mem_primeWindow.mp hs).1
    have hsR : (s : ℝ) < R := (mem_primeWindow.mp hs).2.2.2.trans_le hzR
    have hcoef := (div_lt_one (Real.log_pos hR)).mpr (Real.log_lt_log (Nat.cast_pos.mpr hsp.pos) hsR)
    exact div_nonneg zero_le_one (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hsp.two_le)) (sub_nonneg.mpr hcoef.le))
  have hw (s : ℕ) (hs : s ∈ F) :
      Theta N Q {d * s} (fun _ => 1) =
        Theta N Q {d} (fun _ => 1) * wuPrimeCoefficientWeight (fun _ => 1) R s := by
    obtain ⟨hsp, hsc, _, _⟩ := mem_primeWindow.mp hs
    obtain ⟨hscN, hscD⟩ := Nat.coprime_mul_iff_right.mp hsc
    have hs2 : 2 < s := by
      refine lt_of_le_of_ne hsp.two_le ?_
      intro h
      exact (hsp.coprime_iff_not_dvd.mp hscN) (h ▸ even_iff_two_dvd.mp he)
    have ht (k : ℕ) : atomTheta N k (Q / (k : ℝ)) = Theta N Q {k} (fun _ => 1) := by
      simp only [atomTheta, Theta, Finset.sum_singleton, one_mul]
      ring
    have h := atomTheta_insertion (Q := Q) (by omega : 0 < N) hd hsp hs2
      (Nat.coprime_mul_iff_right.mpr ⟨hscD, hscN⟩) hR
    change atomTheta N (d * s) (Q / ((d * s : ℕ) : ℝ)) =
      atomTheta N d R / (((s : ℝ) - 2) * (1 - Real.log s / Real.log R)) at h
    rw [ht, ht] at h
    rw [h]
    unfold wuPrimeCoefficientWeight
    simp only [div_eq_mul_inv, one_mul]
  have htheta : 0 ≤ Theta N Q {d} (fun _ => 1) :=
    (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN4 Q {d} (fun _ => 1)
      (fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hd) (fun _ _ => zero_le_one)
      (fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hR)
      ⟨d, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hmain : (∑ s ∈ F, wuPrimeCoefficientWeight (fun _ => 1) R s) ≤
      Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => hnon s hs)).trans
    change (∑ s ∈ primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) (cutoff Q b (227 / 50)),
      wuPrimeCoefficientWeight (fun _ => 1) R s) ≤ _
    rw [hz]
    change (∑ s ∈ primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) (R ^ (1 / g)),
      wuPrimeCoefficientWeight (fun _ => 1) R s) ≤ _
    simp only [one_div]
    linarith only [hquad']
  unfold seedSingletonFibreMass
  rw [if_pos hp]
  change (∑ s ∈ F, Theta N Q {d * s} (fun _ => 1)) ≤ _
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum, mul_comm (Real.log _ + epsilon) (Theta N Q {d} (fun _ => 1))]
  exact mul_le_mul_of_nonneg_left hmain htheta


/-- Both original negative counts, indexed by the original outer window. -/
def seedSingletonOuterCount (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) : ℝ :=
  ∑ p ∈ primeWindow 1 (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)),
    cleanCount N b (b * p) (seedSingletonFeedbackCut N Q b j p)

private theorem seedSingletonOuterCount_eq {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (j : Fin 3) :
    seedSingletonOuterCount N Q b j =
      (∑ r ∈ singletonParents N Q b j,
        cleanCount N b (b * r.val) (cutoff Q (b * r.val) (16 / 5))) +
      ∑ p ∈ primeWindow 1 (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)) \
        (singletonParents N Q b j).map Fin.valEmbedding,
        cleanCount N b (b * p) (cutoff Q b (227 / 50)) := by
  let A := singletonParents N Q b j
  let D := A.map Fin.valEmbedding
  let W := primeWindow 1 (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j))
  let f (p : ℕ) := cleanCount N b (b * p) (seedSingletonFeedbackCut N Q b j p)
  have hsub : D ⊆ W := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hpp, _, hlo, hhi⟩ := mem_primeWindow.mp (selectedSingleton_data hU hr).1
    exact mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right _, hlo, hhi⟩
  change ∑ p ∈ W, f p = _
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · change ∑ p ∈ A.map Fin.valEmbedding, f p = _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r hr
    have hm : r.val ∈ D := Finset.mem_map.mpr ⟨r, hr, rfl⟩
    change cleanCount N b (b * r.val) (if r.val ∈ D then cutoff Q (b * r.val) (16 / 5)
      else cutoff Q b (227 / 50)) = _
    rw [if_pos hm]
  · apply Finset.sum_congr rfl
    intro p hp
    have hm : p ∉ D := (Finset.mem_sdiff.mp hp).2
    change cleanCount N b (b * p) (if p ∈ D then cutoff Q (b * p) (16 / 5)
      else cutoff Q b (227 / 50)) = _
    rw [if_neg hm]

/-- Exact extracted mass, reindexed over the native coprime outer window. -/
private theorem seedSingleton_fibre_sum_eq {N b : ℕ} {Q : ℝ}
    (hU : 1 < Q / (b : ℝ)) (j : Fin 3) :
    (∑ p ∈ primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)),
      seedSingletonFibreMass N Q b j p) =
      ∑ r ∈ seedFeedbackSingles N Q b j, Theta N Q {b * r.1.val * r.2.val} (fun _ => 1) := by
  let F := seedFeedbackSingles N Q b j
  let A := singletonParents N Q b j
  let D := A.map Fin.valEmbedding
  let P := primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j))
  let C (r : Fin (N+1)) (s : ℕ) := Theta N Q {b * r.val * s} (fun _ => 1)
  let M := seedSingletonFibreMass N Q b j
  have hsub : D ⊆ P := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    exact (selectedSingleton_data hU hr).1
  change ∑ p ∈ P, M p = ∑ r ∈ F, C r.1 r.2.val
  rw [← Finset.sum_sdiff hsub]
  have hzero : (∑ p ∈ P \ D, M p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact if_neg (Finset.mem_sdiff.mp hp).2
  rw [hzero, zero_add, Finset.sum_map]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := A) (g := Prod.fst)
    (fun p hp => Finset.mem_image_of_mem Prod.fst hp) (fun r => C r.1 r.2.val)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro r hr
  have hm : r.val ∈ D := Finset.mem_map.mpr ⟨r, hr, rfl⟩
  have hmass : M r.val = ∑ s ∈ singletonSeconds N Q b j r, C r s := by
    rw [singletonSeconds_eq_window hU j hr]
    exact if_pos hm
  change M r.val = _
  rw [hmass]
  unfold singletonSeconds
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
  · intro p hp p' hp' heq
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) (Fin.ext heq)

/-- The unextracted positive inner counts can only see centre outputs:
all coprime inner primes were already extracted; the parent cleaning
excludes a repeated parent factor. Use the original prime-prefix
multiplicity lemma at rank six. -/
private theorem singleton_inner_centre_le {N : ℕ} {Q : ℝ} {E : ℕ × ℕ → Prop}
    (hN4 : 4 ≤ N) (he : Even N) (S : Finset Four)
    (hS : S ⊆ P5U1011JointOverlap.jointSelector N E) (hQN : Q ≤ N)
    (hf : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    (j : Fin 3) :
    (∑ t ∈ S, ∑ r ∈ singletonParents N Q (fullPrefix t) j,
      ∑ s ∈ primeWindow 1 (cutoff Q (fullPrefix t * r.val) (16 / 5))
          (cutoff Q (fullPrefix t) (227 / 50)) \ singletonSeconds N Q (fullPrefix t) j r,
        cleanCount N (fullPrefix t) (fullPrefix t * r.val * s) (s : ℝ)) ≤
      ((2 * ⌊1 / (a / (2 * (227 / 50)))⌋₊ ^ 6 : ℕ) : ℝ) * N.primeFactors.card := by
  let A := S.sigma fun t => (singletonParents N Q (fullPrefix t) j).sigma fun r =>
    primeWindow 1 (cutoff Q (fullPrefix t * r.val) (16 / 5)) (cutoff Q (fullPrefix t) (227 / 50)) \
      singletonSeconds N Q (fullPrefix t) j r
  let R := N.primeFactors.filter (fun r => r < N)
  let mod (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) := fullPrefix l.1 * l.2.1.val * l.2.2
  let sl (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) := pairSlot ⟨l.1, 0, (l.2.1.val,l.2.2)⟩
  let C (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) := cleanCount N (fullPrefix l.1) (mod l) (l.2.2 : ℝ)
  let M : ℕ := 2 * ⌊1 / (a / (2 * (227 / 50)))⌋₊ ^ 6
  let e : ℝ := a / (2 * (227 / 50))
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hb (t : Four) (ht : t ∈ S) : 0 < fullPrefix t :=
    Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos)
  have hU (t : Four) (ht : t ∈ S) : 1 < Q / (fullPrefix t : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (hf t ht)
  have hslot (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) (hl : l ∈ A) (i : Fin 6) :
      (sl l i).Prime ∧ (N : ℝ) ^ e ≤ (sl l i : ℝ) := by
    obtain ⟨ht,hrest⟩ := Finset.mem_sigma.mp hl
    obtain ⟨hr,hs⟩ := Finset.mem_sigma.mp hrest
    obtain ⟨hwin,_,_⟩ := selectedSingleton_data (hU l.1 ht) hr
    obtain ⟨hrP,_,hrlo,hrhi⟩ := mem_primeWindow.mp hwin
    obtain ⟨hsP,_,hslo,_⟩ := mem_primeWindow.mp (Finset.mem_sdiff.mp hs).1
    have hrwin := mem_primeWindow.mpr ⟨hrP, Nat.coprime_one_right _, hrlo,hrhi⟩
    have hsel : l.2.1.val ∈ (singletonParents N Q (fullPrefix l.1) j).map Fin.valEmbedding :=
      Finset.mem_map.mpr ⟨l.2.1,hr,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hy,_,_,_,_,_⟩ := singleton_outer_geometry hN (hb l.1 ht) hQN (hf l.1 ht) j hrwin
    rw [seedSingletonFeedbackCut, if_pos hsel] at hy
    have hcut : (N : ℝ) ^ e ≤ cutoff Q (fullPrefix l.1) (227 / 50) :=
      (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans (pairCutoff_floor hN (hf l.1 ht))
    have hold (k : Fin 4) : (slots l.1 k).Prime ∧ (N : ℝ) ^ e ≤ (slots l.1 k : ℝ) :=
      ⟨slots_prime (hS ht) k, (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans
        (joint_slot_floor hN (hS ht) k)⟩
    fin_cases i
    · exact hold 0
    · exact hold 1
    · exact hold 2
    · exact hold 3
    · exact ⟨hrP,hcut.trans hrlo⟩
    · exact ⟨hsP,hy.trans hslo⟩
  have hprod (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) : (∏ i, sl l i) = mod l :=
    pairModulus_eq_prod ⟨l.1,0,(l.2.1.val,l.2.2)⟩
  have hinj : ∀ ⦃l k⦄, l ∈ A → k ∈ A → sl l = sl k → l = k := by
    rintro ⟨t,r,s⟩ ⟨t',r',s'⟩ _ _ hh
    have heq := pairLabel_eq_of_tag_slot (j := ⟨t,0,(r.val,s)⟩) (k := ⟨t',0,(r'.val,s')⟩) rfl hh
    have ht : t = t' := congrArg Sigma.fst heq
    have hp := congrArg (fun l : PairLabel => l.2.2) heq
    have hr : r = r' := Fin.ext (congrArg Prod.fst hp)
    have hs : s = s' := congrArg Prod.snd hp
    subst t'; subst r'; subst s'
    rfl
  have hterm (l : Σ _ : Four, Σ _ : Fin (N+1), ℕ) (hl : l ∈ A) : C l ≤
      ∑ n ∈ R, if mod l ∣ N - n then (1 : ℝ) else 0 := by
    obtain ⟨ht,hrest⟩ := Finset.mem_sigma.mp hl
    obtain ⟨hr,hs⟩ := Finset.mem_sigma.mp hrest
    let b := fullPrefix l.1
    let r := l.2.1
    let s := l.2.2
    have hsw := mem_primeWindow.mp (Finset.mem_sdiff.mp hs).1
    have hrw := mem_primeWindow.mp (selectedSingleton_data (hU l.1 ht) hr).1
    have hsr : s < r.val := by exact_mod_cast hsw.2.2.2.trans_le hrw.2.2.1
    have hcopR : s.Coprime r.val :=
      hsw.1.coprime_iff_not_dvd.mpr (fun h =>
        hsr.ne (((Nat.dvd_prime hrw.1).mp h).resolve_left hsw.1.ne_one))
    have hmiss := (Finset.mem_sdiff.mp hs).2
    rw [singletonSeconds_eq_window (hU l.1 ht) j hr] at hmiss
    rw [← Finset.sum_filter]
    unfold C cleanCount
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card (fun n hn => by
      obtain ⟨hnLit,hclean⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnLt,hnP,hd,_⟩ := (mem_literalCarrier_iff hN4 he).mp hnLit
      change b * r.val * s ∣ N - n at hd
      have hd' : (r.val * s) ∣ (N - n) / b := by
        apply (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right b r.val).trans (dvd_mul_right _ _) |>.trans hd)).mpr
        simpa only [← mul_assoc] using hd
      have hcopB : s.Coprime b :=
        ((hclean.2.coprime_dvd_right ((dvd_mul_left s r.val).trans hd')).symm)
      have hsn : ¬ s.Coprime N := by
        intro hnC
        exact hmiss (mem_primeWindow.mpr ⟨hsw.1, Nat.coprime_mul_iff_right.mpr
          ⟨hnC, Nat.coprime_mul_iff_right.mpr ⟨hcopB,hcopR⟩⟩, hsw.2.2⟩)
      have hsN : s ∣ N := Not.imp_symm hsw.1.coprime_iff_not_dvd.mpr hsn
      have hsDiv := (dvd_mul_left s (b * r.val)).trans hd
      have hsnEq : s = n := ((Nat.dvd_prime hnP).mp (by
        have h := Nat.dvd_sub hsN hsDiv
        rwa [show N - (N - n) = n by omega] at h)).resolve_left hsw.1.ne_one
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hnP, hsnEq ▸ hsN, by omega⟩, hnLt⟩, hd⟩))
  have hsum : (∑ l ∈ A, C l) ≤ (M : ℝ) * N.primeFactors.card := by
    calc
      _ ≤ ∑ l ∈ A, ∑ n ∈ R, if mod l ∣ N - n then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
      _ = ∑ n ∈ R, ∑ l ∈ A, if mod l ∣ N - n then (1 : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ _n ∈ R, (M : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (prime_prefix_count_le (rank := 6) (eta := e) hN
          (Nat.sub_pos_of_lt (Finset.mem_filter.mp hn).2) (Nat.sub_le N n) (by norm_num [e,a])
          (A.filter (fun l => mod l ∣ N - n)) mod (fun _ => 0) sl hprod
          (fun _ _ hl hk _ h => hinj (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hk).1 h)
          (fun l hl => hslot l (Finset.mem_filter.mp hl).1)
          (fun l hl => (Finset.mem_filter.mp hl).2) : _ ≤ M)
      _ ≤ _ := by
        have hcard : R.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
        have hcardR : (R.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast hcard
        simp only [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ (N.primeFactors.card : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg M)
          _ = _ := mul_comm _ _
  simpa only [A, Finset.sum_sigma, C, mod, M] using hsum

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (primeAPError)

/-- The signed AP on the actual negative outer windows at their retained
cutoffs, using the same common-beta native lower coefficients. -/
private def seedSingletonAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ) (beta : ℝ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ b ∈ D, ∑ j : Fin 3,
    ∑ p ∈ primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)),
      let y := seedSingletonFeedbackCut N Q b j p
      let R := Q / ((b * p : ℕ) : ℝ)
      let w := (N : ℝ) ^ (beta ^ 2)
      ∑ k ∈ actualLowerSmallRoughModuli (singletonRetainEven R) ((b * p) * N) N w y,
        if keep ((b * p) * k) then
          actualLowerSmallRoughRho (singletonRetainEven R) ((b * p) * N) N w y ((N : ℝ) ^ beta) k *
            primeAPError N ((b * p) * k) N else 0

def seedSingletonFeedbackLong (N : ℕ) (Q : ℝ) (D : Finset ℕ) (beta X : ℝ) : ℝ :=
  seedSingletonAPPart N Q D beta (fun m => panModulusCutoff N X < m)

def seedExtractedSingletonMass (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, ∑ j : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b j,
    Theta N Q {b * r.1.val * r.2.val} (fun _ => 1)

set_option maxHeartbeats 1000000 in
/-- The original three negative singleton complements, after paying the
exact extracted nested mass and the two independent short/centre
allowances. This is an estimate for the actual F086 remainder. -/
theorem exists_cell_negative_feedback_remainders_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
      ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        (∑ t ∈ S, ∑ i : Fin 3, singletonRemainder N Q (fullPrefix t) i) ≤
          -(((∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)) - epsilon) *
            Theta N Q D (fun _ => 1)) -
          seedExtractedSingletonMass N Q D -
          seedSingletonFeedbackLong N Q D beta X + reserve * singularNormalization N := by
  intro B p level hshort
  let e : ℝ := a / (2 * (227 / 50))
  let loss := min 1 (epsilon / 36)
  have he : 0 < e := by norm_num [e,a]
  have hloss : 0 < loss := lt_min zero_lt_one (by positivity)
  obtain ⟨hprofile,hlevel⟩ := cell_level_bounds heta j hordinary
  obtain ⟨beta,hβ,hβ8,hβcap,hβe,Tchild,hTchild,hnative⟩ :=
    exists_singleton_common_beta_log_child_lower he (half_pos hloss) (sub_pos.mpr hlevel)
  obtain ⟨T,hT,hmult⟩ := singleton_prime_multiplier he (show 0 < epsilon / 6 by positivity)
  obtain ⟨Ttrim,_,htrimPaid⟩ := exists_singleton_trim_theta_budget he (show 0 < epsilon / 6 by positivity)
  obtain ⟨X,hX,C,_,hshortAP⟩ := common_beta_short_marked_singleton_log_saving_on_windows
    (ι := Four) (rank := 4) (beta := beta) (U := 3) he (W := 1) zero_le_one (by norm_num)
  have hpay := p5z_eventually_logCube_le_singularNormalization C (reserve / 2) (half_pos hreserve)
  let M : ℕ := 2 * ⌊1 / e⌋₊ ^ 6
  have hcentre := eventually_powerLog_le_singularNormalization
    ((3 * (M : ℝ)) / Real.log 2) 0 1 (by norm_num) (reserve / 2) (half_pos hreserve)
  refine ⟨beta,hβ,hβ8,by linarith only [hβcap],hβe,X,hX,?_⟩
  filter_upwards [eventually_ge_atTop Tchild,eventually_ge_atTop T,eventually_ge_atTop Ttrim,
    hshortAP,hpay,hcentre,eventually_seedSingleton_fibre_le (loss/2) (half_pos hloss)]
    with N hNTchild hNT hNTtrim hshortN hpayN hcentreN hfibre
  intro hEven Q S D
  have hN4 := hT.trans hNT
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  have hf (t : Four) (ht : t ∈ S) := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU (t : Four) (ht : t ∈ S) : 1 < Q / (fullPrefix t : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (hf t ht)
  let z (b : ℕ) := cutoff Q b (227 / 50)
  let P (b : ℕ) (i : Fin 3) := primeWindow (b * N) (z b) (cutoff Q b (singletonArgs i))
  let y (b : ℕ) (i : Fin 3) (p : ℕ) := seedSingletonFeedbackCut N Q b i p
  let A (b : ℕ) (i : Fin 3) (p : ℕ) :=
    singletonCommonBetaRemainder N (b * p) N ((N : ℝ) ^ (beta ^ 2))
      (y b i p) (Q / ((b * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)
  let th (b : ℕ) := Theta N Q {b} (fun _ => 1)
  let K := (∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)) - epsilon
  have hb (t : Four) (ht : t ∈ S) : 0 < fullPrefix t :=
    Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos)
  have hzfloor (t : Four) (ht : t ∈ S) : (N : ℝ) ^ e ≤ z (fullPrefix t) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans (pairCutoff_floor hN (hf t ht))
  have htheta (k : ℕ) : atomTheta N k (Q / (k : ℝ)) = Theta N Q {k} (fun _ => 1) := by
    simp only [atomTheta,Theta,Finset.sum_singleton,one_mul]
    ring
  have hrow (t : Four) (ht : t ∈ S) (i : Fin 3) :
      (singletonBase (227 / 50) (singletonArgs i) - epsilon / 3) * th (fullPrefix t) +
        (∑ p ∈ P (fullPrefix t) i, seedSingletonFibreMass N Q (fullPrefix t) i p) +
        (∑ p ∈ P (fullPrefix t) i, A (fullPrefix t) i p) ≤
      seedSingletonOuterCount N Q (fullPrefix t) i := by
    let b := fullPrefix t
    let U := Q / (b : ℝ)
    let g := childArg U (227 / 50)
    let stat (p : ℕ) := (Real.log (g p - 1) - loss) * Theta N Q {b * p} (fun _ => 1)
    let native (p : ℕ) := (sieveCount N (b * p) ((b * p) * N) (y b i p) : ℝ)
    have hUb := hU t ht
    have hbb := hb t ht
    have hzU : z b ≤ U := Real.rpow_le_self_of_one_le hUb.le (by norm_num)
    have hbN : b ≤ N := by
      exact_mod_cast ((one_lt_div (Nat.cast_pos.mpr hbb)).mp hUb).le.trans hQN
    have hsize : (b : ℝ) * (N : ℝ) ^ e ≤ N := by
      rw [mul_comm]
      exact ((le_div_iff₀ (Nat.cast_pos.mpr hbb)).mp ((hzfloor t ht).trans hzU)).trans hQN
    have hth0 : 0 ≤ th b :=
      (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN4 Q {b} (fun _ => 1)
        (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hbb) (fun _ _ => zero_le_one)
        (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hUb) ⟨b,Finset.mem_singleton_self _,zero_lt_one⟩).le
    have hj : 2 ≤ singletonArgs i ∧ singletonArgs i ≤ 227 / 50 ∧
        2 ≤ (227 / 50 : ℝ) * (1 - 1 / singletonArgs i) := by fin_cases i <;> norm_num [singletonArgs]
    have hstat (p : ℕ) (hp : p ∈ P b i) :
        stat p + seedSingletonFibreMass N Q b i p + A b i p ≤ native p := by
      obtain ⟨hpP,hpc,hpl,hph⟩ := mem_primeWindow.mp hp
      have hp' := mem_primeWindow.mpr ⟨hpP,Nat.coprime_one_right _,hpl,hph⟩
      obtain ⟨hd,hdN,hR,hRN,hgLo,hgHi,hsLo,hsHi,hgs,hyLow,hyz,hzR,harg,_,_⟩ :=
        singleton_outer_geometry hN hbb hQN (hf t ht) i hp'
      let d := b * p
      let R := Q / (d : ℝ)
      let s : ℝ := if p ∈ (singletonParents N Q b i).map Fin.valEmbedding then 16 / 5 else g p
      have hycap := hyz.trans (hzR.trans hRN)
      have hc := hnative N d N hNTchild hEven hd hdN (y b i p) R s hyLow hycap hR hRN harg hsLo hsHi
      rw [htheta] at hc
      have hth : 0 ≤ Theta N Q {d} (fun _ => 1) :=
        (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN4 Q {d} (fun _ => 1)
          (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hd) (fun _ _ => zero_le_one)
          (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hR) ⟨d,Finset.mem_singleton_self _,zero_lt_one⟩).le
      have hmass : stat p + seedSingletonFibreMass N Q b i p ≤
          (Real.log (s - 1) - loss / 2) * Theta N Q {d} (fun _ => 1) := by
        by_cases hm : p ∈ (singletonParents N Q b i).map Fin.valEmbedding
        · have hfi := hfibre hEven Q b hbb hQN (hf t ht) i p hm
          change seedSingletonFibreMass N Q b i p ≤
            (Real.log ((11 / 5 : ℝ) / (g p - 1)) + loss / 2) * Theta N Q {d} (fun _ => 1) at hfi
          rw [Real.log_div (by norm_num) (by linarith only [hgLo] : g p - 1 ≠ 0)] at hfi
          dsimp only [s,stat]
          rw [if_pos hm,show (16 / 5 : ℝ) - 1 = 11 / 5 by norm_num]
          linarith only [hfi]
        · rw [seedSingletonFibreMass, if_neg hm, add_zero]
          dsimp only [s,stat]
          rw [if_neg hm]
          exact mul_le_mul_of_nonneg_right (by linarith only [hloss]) hth
      exact (add_le_add hmass le_rfl).trans hc
    have hsum := Finset.sum_le_sum hstat
    simp only [Finset.sum_add_distrib] at hsum
    have hmain := mul_le_mul_of_nonneg_right (hmult N b hNT hbb hbN U (227 / 50) (singletonArgs i) loss
      hUb hj.1 hj.2.1 (by norm_num) hj.2.2 (hzfloor t ht) hloss.le (min_le_left _ _)
      ((min_le_right _ _).trans_eq (by ring : epsilon / 36 = (epsilon / 6) / 6))) hth0
    have hcollect : (∑ p ∈ P b i, (Real.log (g p - 1) - loss) /
        (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U))) * th b =
        ∑ p ∈ P b i, stat p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpp,hpc,_,_⟩ := mem_primeWindow.mp hp
      have hp2 : 2 < p := by
        refine lt_of_le_of_ne hpp.two_le ?_
        intro hh
        exact (hpp.coprime_iff_not_dvd.mp (hpc.of_dvd_right (dvd_mul_left N b))) (hh ▸ even_iff_two_dvd.mp hEven)
      unfold stat
      rw [← htheta,atomTheta_insertion (by omega : 0 < N) hbb hpp hp2 hpc hUb,htheta]
      change _ = (Real.log (g p - 1) - loss) *
        (th b / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U)))
      ring
    change _ ≤ (∑ p ∈ P b i, (Real.log (g p - 1) - loss) /
      (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log U))) * th b at hmain
    rw [hcollect] at hmain
    have hsupport : ∀ p ∈ primeWindow 1 (z b) (cutoff Q b (singletonArgs i)),
        (N : ℝ) ^ e ≤ y b i p ∧ y b i p ≤ p := by
      intro p hp
      obtain ⟨_,_,_,_,_,_,_,_,_,hyl,hyz,_,_,_,_⟩ :=
        singleton_outer_geometry hN hbb hQN (hf t ht) i hp
      exact ⟨hyl,hyz.trans (mem_primeWindow.mp hp).2.2.1⟩
    have htrim := native_singleton_le_clean_at_cutoffs hN4 hEven hbb he (hzfloor t ht) (y b i) hsupport
    have hdFloor (q : ℕ) (hq : q ∈ b.primeFactors) : (N : ℝ) ^ e ≤ q := by
      obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      change q ∣ ∏ k : Fin 4, slots t k at hqd
      obtain ⟨k,_,hqk⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (slots t)).mp hqd
      rw [(Nat.prime_dvd_prime_iff_eq hqP (slots_prime (hS ht) k)).mp hqk]
      exact (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans (joint_slot_floor hN (hS ht) k)
    have hpaid := htrimPaid N b hNTtrim hbb hbN Q hQN hUb hdFloor hsize
    rw [htheta] at hpaid
    change (2 / e) * _ ≤ (epsilon / 6) * th b at hpaid
    change (∑ p ∈ P b i, native p) ≤ seedSingletonOuterCount N Q b i + _ at htrim
    linarith only [htrim,hpaid,hsum,hmain]
  have hscalar : (∑ i : Fin 3, (singletonBase (227 / 50) (singletonArgs i) - epsilon / 3)) = K := by
    unfold K
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  let Outer := ∑ t ∈ S, ∑ i : Fin 3, seedSingletonOuterCount N Q (fullPrefix t) i
  let Mass := ∑ t ∈ S, ∑ i : Fin 3, ∑ p ∈ P (fullPrefix t) i, seedSingletonFibreMass N Q (fullPrefix t) i p
  let AP := ∑ t ∈ S, ∑ i : Fin 3, ∑ p ∈ P (fullPrefix t) i, A (fullPrefix t) i p
  have hTheta : Theta N Q D (fun _ => 1) = ∑ t ∈ S, th (fullPrefix t) := by
    simp only [Theta,D,th,Finset.sum_singleton,one_mul,Finset.mul_sum]
    rw [Finset.sum_image huniq]
  have houter : K * Theta N Q D (fun _ => 1) + Mass + AP ≤ Outer := by
    rw [hTheta]
    unfold Mass AP Outer
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    rw [← hscalar,Finset.sum_mul]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hrow t ht i)
  have hmass : Mass = seedExtractedSingletonMass N Q D := by
    unfold Mass seedExtractedSingletonMass D
    rw [Finset.sum_image huniq]
    exact Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun i _ =>
      seedSingleton_fibre_sum_eq (hU t ht) i))
  have hpart (b : ℕ) (i : Fin 3) (p : ℕ) :
      A b i p =
      ∑ k ∈ actualLowerSmallRoughModuli (singletonRetainEven (Q / ((b*p:ℕ):ℝ))) ((b*p)*N) N
        ((N:ℝ)^(beta^2)) (y b i p),
        ((if (b*p)*k ≤ panModulusCutoff N X then
          actualLowerSmallRoughRho (singletonRetainEven (Q / ((b*p:ℕ):ℝ))) ((b*p)*N) N
            ((N:ℝ)^(beta^2)) (y b i p) ((N:ℝ)^beta) k * primeAPError N ((b*p)*k) N else 0) +
        (if panModulusCutoff N X < (b*p)*k then
          actualLowerSmallRoughRho (singletonRetainEven (Q / ((b*p:ℕ):ℝ))) ((b*p)*N) N
            ((N:ℝ)^(beta^2)) (y b i p) ((N:ℝ)^beta) k * primeAPError N ((b*p)*k) N else 0)) := by
    unfold A singletonCommonBetaRemainder
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (b*p)*k ≤ panModulusCutoff N X
    · simp only [if_pos hk,if_neg (not_lt_of_ge hk),add_zero]
    · simp only [if_neg hk,if_pos (lt_of_not_ge hk),zero_add]
  have hAP : AP = seedSingletonAPPart N Q D beta (fun m => m ≤ panModulusCutoff N X) +
      seedSingletonFeedbackLong N Q D beta X := by
    simp only [AP,seedSingletonFeedbackLong,seedSingletonAPPart,D,Finset.sum_image huniq,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl (fun p _ => hpart (fullPrefix t) i p)))
  have hshortBound : |seedSingletonAPPart N Q D beta (fun m => m ≤ panModulusCutoff N X)| ≤
      reserve / 2 * singularNormalization N := by
    have hh := hshortN N (fun _ => Q) (fun t i => P (fullPrefix t) i)
      (fun t i p => y (fullPrefix t) i p) S fullPrefix (fun _ => 1) slots
      U1011OriginalSixteenNativeHarmonic.slots_injective.injOn (fun _ _ => rfl)
      (fun t ht => slots_prime (hS ht)) (fun t ht => subproduct_coprime_target (hS ht) Finset.univ)
      (fun t ht i => (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans
        (joint_slot_floor hN (hS ht) i))
      (fun t ht i p hp => by
        obtain ⟨hpp,hpc,hpl,_⟩ := mem_primeWindow.mp hp
        exact ⟨hpp,hpc,(hzfloor t ht).trans hpl⟩) (fun _ _ => by norm_num)
    apply le_trans _ hpayN
    simpa only [seedSingletonAPPart,D,Finset.sum_image huniq,one_mul,P,z,y,Real.rpow_ofNat] using hh
  let Inner := ∑ t ∈ S, ∑ i : Fin 3, ∑ r ∈ singletonParents N Q (fullPrefix t) i,
      ∑ s ∈ primeWindow 1 (cutoff Q (fullPrefix t * r.val) (16 / 5))
          (cutoff Q (fullPrefix t) (227 / 50)) \ singletonSeconds N Q (fullPrefix t) i r,
        cleanCount N (fullPrefix t) (fullPrefix t * r.val * s) (s : ℝ)
  have hinner : Inner ≤ reserve / 2 * singularNormalization N := by
    have h0 : Inner ≤ 3 * (M : ℝ) * N.primeFactors.card := by
      unfold Inner
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _i : Fin 3, (M : ℝ) * N.primeFactors.card :=
          Finset.sum_le_sum (fun i _ => singleton_inner_centre_le hN4 hEven S hS hQN hf i)
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hcard := (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N (by omega : 0 < N))
    refine h0.trans ((mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 3 * (M : ℝ))).trans ?_)
    calc
      _ = ((3 * (M : ℝ)) / Real.log 2) * Real.log N := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero,mul_one,pow_one] using hcentreN
  have hrem : (∑ t ∈ S, ∑ i : Fin 3, singletonRemainder N Q (fullPrefix t) i) = -Outer + Inner := by
    unfold Outer Inner
    simp only [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro i _
    rw [seedSingletonOuterCount_eq (hU t ht) i]
    unfold singletonRemainder
    ring
  rw [hrem]
  linarith only [houter,hmass,hAP,(abs_le.mp hshortBound).1,hinner]


open P2EnhancedTwentyOneTrimError (trimExceptions trim_of_notMem trimExceptions_card_le)
open P2EnhancedLiteralSieveError (exceptionalOutputs)
open P2EnhancedPrefixMaskDefect (quotientCarrier)
open P5U6CausalLevelGeometry (manuscript_switch_tuple_mem manuscript_switch_cutoff_mem)
open P2EnhancedThetaReciprocalMass (Theta_lower)
open P2EnhancedCollisionThetaPayment (power_log_error_budget residual_level_le_N)
open MathlibNt.SieveTheory.SingularSeries (liuUniversalProduct liuUniversalProduct_pos)

/-- The cleaned original anchors are contained in the already estimated
native source carriers. -/
private theorem clean_anchor_le_source (N b : ℕ) (z : ℝ) :
    cleanCount N b b z ≤ (sourceSieveCount N b (b * N) z : ℝ) := by
  have hsub : cleanCarrier N b b z ⊆ sieveCarrier N b (b * N) z := by
    intro r hr
    obtain ⟨hr, _⟩ := Finset.mem_filter.mp hr
    change r ∈ sieveCarrier N b 1 z at hr
    obtain ⟨hR,hp,hd,hs⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hR,hp,hd,fun q hq _ => hs q hq (Nat.coprime_one_right _)⟩
  unfold cleanCount sourceSieveCount
  rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right b N)]
  exact_mod_cast Finset.card_le_card hsub

/-- Both clean anchors use exactly the existing Gamma1 estimate. -/
theorem exists_cell_clean_anchors_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, (4 * cleanCount N (fullPrefix t) (fullPrefix t) (cutoff Q (fullPrefix t) (227 / 50)) +
        cleanCount N (fullPrefix t) (fullPrefix t) (cutoff Q (fullPrefix t) (353 / 100)))) ≤
      (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon) *
        Theta N Q D (fun _ => 1) + gammaOneLongAP N Q D X + reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨X,hX,hbound⟩ := exists_cell_gammaOne_long E heta j hordinary epsilon reserve hepsilon hreserve hshort
  refine ⟨X,hX,?_⟩
  filter_upwards [hbound] with N hbound
  intro he Q S D
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  refine le_trans ?_ (hbound he)
  unfold gammaOne
  rw [Finset.sum_image huniq]
  exact Finset.sum_le_sum (fun t _ => add_le_add
    (mul_le_mul_of_nonneg_left (clean_anchor_le_source N (fullPrefix t) _) (by norm_num))
    (clean_anchor_le_source N (fullPrefix t) _))

/-- The original closed word dictionary is exhaustive for the increasing
colour words in the thirteen retained boxes. -/
private theorem closed_word_back {i : ℕ} (hi : i ∈ Finset.Icc 9 21) (w : List ℕ)
    (hs : w.Pairwise (· ≤ ·))
    (hf : List.Forall₂ (fun k (I : ℕ × ℕ) => I.1 ≤ k ∧ k ≤ I.2) w (manuscriptBox i)) :
    w ∈ secondFunctionalMotherGammaWords i := by
  obtain ⟨h9,h21⟩ := Finset.mem_Icc.mp hi
  interval_cases i
  all_goals
    simp only [manuscriptBox] at hf
    repeat' (rw [List.forall₂_cons_right_iff] at hf; obtain ⟨q,u,hq,hf,rfl⟩ := hf)
    simp_all [secondFunctionalMotherGammaWords]
    omega

/-- A colour is in its closed box's band range unless the selected prime
lies on the upper boundary. -/
private theorem colour_fits_closed {x y z w v : ℝ} {q k l : ℕ}
    (_hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) (_hwv : w ≤ v)
    (hk : k ≤ 3) (hl : l ≤ 3)
    (hlo : edge x y z w v k ≤ (q : ℝ))
    (hhi : (q : ℝ) < edge x y z w v (l+1)) :
    k ≤ secondFunctionalMotherColour y z w q ∧ secondFunctionalMotherColour y z w q ≤ l := by
  interval_cases k
  all_goals interval_cases l
  all_goals
    norm_num [edge] at hlo hhi
    unfold secondFunctionalMotherColour
    split_ifs <;> norm_num <;> linarith

private def seedEdges (Q : ℝ) (b : ℕ) : Finset ℝ :=
  {cutoff Q b (227 / 50), cutoff Q b (353 / 100), cutoff Q b (29 / 10),
    cutoff Q b (61 / 25), cutoff Q b (11 / 5)}

/-- The only difference between the manuscript closed words and the
already estimated native colour words is the endpoint or target-divisor
exception. No unit cofactor is removed. -/
private theorem closed_tail_mem_native {N b i : ℕ} {Q : ℝ} {l : List ℕ}
    (hU : 1 ≤ Q / (b : ℝ)) (hi : i ∈ Finset.Icc 9 21)
    (hl : l ∈ manuscriptTuples (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
      (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) i)
    (hclean : ∀ q ∈ l, q.Coprime N ∧ (q : ℝ) ∉ seedEdges Q b) :
    l ∈ seedSwitchTuples N Q b i := by
  let x := cutoff Q b (227 / 50)
  let y := cutoff Q b (353 / 100)
  let z := cutoff Q b (29 / 10)
  let w := cutoff Q b (61 / 25)
  let v := cutoff Q b (11 / 5)
  let col := secondFunctionalMotherColour y z w
  obtain ⟨hxy,hyz,hzw,hwv⟩ := P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU
  obtain ⟨hraw,hbox⟩ := Finset.mem_filter.mp hl
  obtain ⟨hlen,hord,hpr⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp hraw
  have hi8 : ¬ i ≤ 8 := by have := (Finset.mem_Icc.mp hi).1; omega
  change List.Forall₂ (fun (q : ℕ) (I : ℕ × ℕ) =>
    if i ≤ 8 then edge x y z w v I.1 < (q : ℝ) ∧ (q : ℝ) < edge x y z w v (I.2+1)
    else edge x y z w v I.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ edge x y z w v (I.2+1)) l (manuscriptBox i) at hbox
  simp only [if_neg hi8] at hbox
  have hI (I : ℕ × ℕ) (hI : I ∈ manuscriptBox i) : I.1 ≤ 3 ∧ I.2 ≤ 3 := by
    obtain ⟨h9,h21⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> simp [manuscriptBox] at hI <;> aesop
  have hed (j : ℕ) : edge x y z w v j ∈ seedEdges Q b := by
    unfold edge seedEdges
    dsimp only [x,y,z,w,v]
    split_ifs <;> simp
  have hupper (j : ℕ) : edge x y z w v j ≤ v := by
    unfold edge
    split_ifs <;> linarith only [hxy,hyz,hzw,hwv]
  have hfits : List.Forall₂ (fun q I => I.1 ≤ col q ∧ col q ≤ I.2) l (manuscriptBox i) := by
    rw [List.forall₂_iff_get] at hbox ⊢
    refine ⟨hbox.1,?_⟩
    intro k hk hk'
    let q := l.get ⟨k,hk⟩
    let I := (manuscriptBox i).get ⟨k,hk'⟩
    have h := hbox.2 k hk hk'
    have hI' := hI I (List.get_mem _ _)
    have hneq : (q : ℝ) ≠ edge x y z w v (I.2+1) :=
      fun he => (hclean q (List.get_mem _ _)).2 (he ▸ hed _)
    exact colour_fits_closed hxy hyz hzw hwv hI'.1 hI'.2 h.1 (h.2.lt_of_ne hneq)
  have htop (q : ℕ) (hq : q ∈ l) : (q : ℝ) < v := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hq
    have hbox' := (List.forall₂_iff_get.mp hbox)
    have hk' : k < (manuscriptBox i).length := hbox'.1 ▸ hk
    have hh := hbox'.2 k hk hk'
    have hle := hh.2.trans (hupper _)
    exact hle.lt_of_ne (fun he => (hclean _ (List.getElem_mem hk)).2 (he ▸ by
      unfold seedEdges; simp [v]))
  refine Finset.mem_filter.mpr ⟨(secondFunctionalMother_tuple_mem _ _ _).mpr
    ⟨hlen,hord,fun q hq => ?_⟩,?_⟩
  · obtain ⟨hqP,_,hqlo,_⟩ := mem_primeWindow.mp (hpr q hq)
    exact mem_primeWindow.mpr ⟨hqP,(hclean q hq).1,hqlo,htop q hq⟩
  · change l.map col ∈ secondFunctionalMotherGammaWords i
    apply closed_word_back hi _
    · rw [List.pairwise_map]
      exact hord.imp (fun h => secondFunctionalMother_colour_monotone y z w h.le)
    · exact List.forall₂_map_left_iff.mpr hfits


/-- The existing output exception set pays precisely the omitted labels
of the two positive switched families. This is a finite count comparison,
not a further distribution estimate. -/
private theorem clean_switch_label_transfer {L : Type*} {N b r : ℕ} {e : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hb : 0 < b) (he' : 0 < e)
    (H : Finset ℝ) (X Y : Finset L) (sl : L → Fin r → ℕ)
    (D : L → ℕ) (y : L → ℝ)
    (hinj : Set.InjOn sl X)
    (hy : ∀ l ∈ X, (N : ℝ) ^ e ≤ y l)
    (hD : ∀ l ∈ X, Sifted 1 (D l) ((N : ℝ) ^ e))
    (hslots : ∀ l ∈ X, ∀ j, (sl l j).Prime ∧ sl l j ∣ D l ∧ (N : ℝ) ^ e ≤ (sl l j : ℝ))
    (hY : ∀ l ∈ X, (∀ j, (sl l j).Coprime N ∧ (sl l j : ℝ) ∉ H) → l ∈ Y) :
    (∑ l ∈ X, cleanCount N b (b * D l) (y l)) ≤
      (∑ l ∈ Y, cleanCount N b (b * D l) (y l)) +
        (1 / e) ^ r * (trimExceptions N b H ((N : ℝ) ^ e)).card := by
  let T := trimExceptions N b H ((N : ℝ) ^ e)
  let A := X.sigma (fun l => cleanCarrier N b (b * D l) (y l))
  let B := Y.sigma (fun l => cleanCarrier N b (b * D l) (y l))
  let C := A.filter (fun l => l.2 ∈ T)
  have hA (l : Sigma (fun _ : L => ℕ)) (hl : l ∈ A) :=
    (mem_literalCarrier_iff hN he).mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hl).2).1
  have hC : (C.card : ℝ) ≤ (1 / e) ^ r * T.card :=
    omega3_labels_card_le_allowed_outputs A (fun l => l.2) (fun l => sl l.1) T
      (by
        intro l hl k hk h
        exact Sigma.ext (hinj (Finset.mem_sigma.mp hl).1 (Finset.mem_sigma.mp hk).1
          (congrArg Prod.snd h)) (heq_of_eq (congrArg Prod.fst h)))
      (by omega) he' (fun l hl => (hA l hl).1)
      (by
        intro l hl j
        obtain ⟨hp,hd,hfloor⟩ := hslots l.1 (Finset.mem_sigma.mp hl).1 j
        exact ⟨hp,(hd.trans (dvd_mul_left _ _)).trans (hA l hl).2.2.1,hfloor⟩)
  have hAB : A ⊆ B ∪ C := by
    intro l hl
    by_cases hT : l.2 ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl,hT⟩)
    · apply Finset.mem_union_left
      obtain ⟨hlX,hlC⟩ := Finset.mem_sigma.mp hl
      obtain ⟨hpN,hp,hdiv,hr⟩ := hA l hl
      have hbdiv : b ∣ N-l.2 := (dvd_mul_right b (D l.1)).trans hdiv
      have hDdiv : D l.1 ∣ (N-l.2)/b := (Nat.dvd_div_iff_mul_dvd hbdiv).mpr hdiv
      have hrough : Sifted 1 ((N-l.2)/b) ((N : ℝ)^e) := by
        have hmul : D l.1 * ((N-l.2)/(b*D l.1)) = (N-l.2)/b := by
          rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hDdiv]
        rw [← hmul, sifted_mul_iff]
        exact ⟨hD l.1 hlX, fun q hq _ hz => hr q hq (hz.trans_le (hy l.1 hlX))⟩
      obtain ⟨_,hend⟩ := trim_of_notMem hb hp hpN hbdiv hrough hT
      have hpNcop : l.2 ∉ N.primeFactors := by
        intro hmem
        exact hT (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
      refine Finset.mem_sigma.mpr ⟨hY l.1 hlX ?_,hlC⟩
      intro j
      obtain ⟨hq,hqD,_⟩ := hslots l.1 hlX j
      refine ⟨hq.coprime_iff_not_dvd.mpr ?_, hend _ hq (hqD.trans hDdiv)⟩
      intro hqN
      have hqo := Nat.dvd_sub hqN ((hqD.trans (dvd_mul_left _ _)).trans hdiv)
      rw [show N-(N-l.2)=l.2 by omega] at hqo
      have hqe := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqo
      exact hpNcop (Nat.mem_primeFactors.mpr ⟨hp,hqe ▸ hqN,by omega⟩)
  have hsum : (A.card : ℝ) ≤ (B.card : ℝ) + C.card := by
    exact_mod_cast (Finset.card_le_card hAB).trans (Finset.card_union_le _ _)
  have hsum' := hsum.trans (add_le_add le_rfl hC)
  simpa only [A,B,Finset.card_sigma,Nat.cast_sum,cleanCount,T] using hsum'

private theorem clean_corner_count_le_native {N b : ℕ} {Q e : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hb : 0 < b) (he' : 0 < e)
    (hz : (N : ℝ)^e ≤ cutoff Q b (227/50)) :
    seedCleanCornerCount N Q b ≤ gammaFiveCorner N Q {b} +
      (1 / e)^2 * (trimExceptions N b (seedEdges Q b) ((N : ℝ)^e)).card := by
  let X := seedCornerPairPrimes 1 Q b
  let Y := seedCornerPairPrimes N Q b
  let z := cutoff Q b (227/50)
  have hw (p : ℕ × ℕ) (hp : p ∈ X) :
      p.1.Prime ∧ p.2.Prime ∧ z ≤ (p.1 : ℝ) ∧ z ≤ (p.2 : ℝ) := by
    have h := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact ⟨(mem_primeWindow.mp h.1).1,(mem_primeWindow.mp h.2).1,
      (mem_primeWindow.mp h.1).2.2.1,(mem_primeWindow.mp h.2).2.2.1⟩
  have htr := clean_switch_label_transfer hN he hb he' (seedEdges Q b) X Y
    (fun p => (![p.1,p.2] : Fin 2 → ℕ)) (fun p => p.1*p.2) (fun _ => z)
    (by intro x _ y _ h; exact Prod.ext (congrFun h 0) (congrFun h 1))
    (fun _ _ => hz)
    (fun p hp => (sifted_mul_iff _ _ _ _).mpr
      ⟨sifted_prime_of_le (hw p hp).1 (hz.trans (hw p hp).2.2.1),
       sifted_prime_of_le (hw p hp).2.1 (hz.trans (hw p hp).2.2.2)⟩)
    (by
      intro p hp j
      have h := hw p hp
      fin_cases j
      · exact ⟨h.1,dvd_mul_right _ _,hz.trans h.2.2.1⟩
      · exact ⟨h.2.1,dvd_mul_left _ _,hz.trans h.2.2.2⟩)
    (by
      intro p hp h
      obtain ⟨hp',hwall⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'',horder⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp''
      obtain ⟨h₁,_,hl₁,hh₁⟩ := mem_primeWindow.mp hp₁
      obtain ⟨h₂,_,hl₂,hh₂⟩ := mem_primeWindow.mp hp₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_primeWindow.mpr ⟨h₁,(h 0).1,hl₁,hh₁⟩,
         mem_primeWindow.mpr ⟨h₂,(h 1).1,hl₂,hh₂⟩⟩,horder⟩,hwall⟩)
  have hnative : (∑ p ∈ Y, cleanCount N b (b*p.1*p.2) z) ≤ gammaFiveCorner N Q {b} := by
    unfold gammaFiveCorner
    rw [Finset.sum_singleton]
    apply Finset.sum_le_sum
    intro p hp
    have h := hw p (by
      obtain ⟨hp',hwall⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp'',horder⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp''
      obtain ⟨h₁,_,hl₁,hh₁⟩ := mem_primeWindow.mp hp₁
      obtain ⟨h₂,_,hl₂,hh₂⟩ := mem_primeWindow.mp hp₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_primeWindow.mpr ⟨h₁,Nat.coprime_one_right _,hl₁,hh₁⟩,
         mem_primeWindow.mpr ⟨h₂,Nat.coprime_one_right _,hl₂,hh₂⟩⟩,horder⟩,hwall⟩)
    have hsub : cleanCarrier N b (b*p.1*p.2) z ⊆ sourceSieveCarrier N (b*p.1*p.2) (b*N) z := by
      intro r hr
      obtain ⟨hr,_⟩ := Finset.mem_filter.mp hr
      change r ∈ sieveCarrier N (b*p.1*p.2) 1 z at hr
      obtain ⟨hR,hp',hd,hs⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨hR,hp',hd,?_⟩
      rw [← Nat.mul_div_cancel' hd, sifted_mul_iff]
      refine ⟨?_,fun q hq _ => hs q hq (Nat.coprime_one_right _)⟩
      rw [sifted_mul_iff, sifted_mul_iff]
      exact ⟨⟨fun q hq hcop _ hqd => (hq.coprime_iff_not_dvd.mp hcop)
        (dvd_mul_of_dvd_left hqd N),sifted_prime_of_le h.1 h.2.2.1⟩,
        sifted_prime_of_le h.2.1 h.2.2.2⟩
    change cleanCount N b (b*p.1*p.2) z ≤ (sourceSieveCount N (b*p.1*p.2) (b*N) z : ℝ)
    unfold cleanCount sourceSieveCount
    exact_mod_cast Finset.card_le_card hsub
  change seedCleanCornerCount N Q b ≤ _
  unfold seedCleanCornerCount at *
  exact (by
    have hh : (∑ p ∈ X, cleanCount N b (b*p.1*p.2) z) ≤
      (∑ p ∈ Y, cleanCount N b (b*p.1*p.2) z) +
        (1/e)^2 * (trimExceptions N b (seedEdges Q b) ((N:ℝ)^e)).card := by
      simpa only [Nat.mul_assoc] using htr
    exact hh.trans (add_le_add hnative le_rfl))

private theorem clean_tail_word_le_native {N b i : ℕ} {Q e : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hb : 0 < b) (he' : 0 < e)
    (hU : 1 ≤ Q / (b : ℝ)) (hi : i ∈ Finset.Icc 9 21)
    (hz : (N : ℝ)^e ≤ cutoff Q b (227/50)) :
    let z := cutoff Q b
    manuscriptGamma N b (z (227/50)) (z (353/100)) (z (29/10)) (z (61/25)) (z (11/5)) i ≤
      (∑ l ∈ seedSwitchTuples N Q b i, ((quotientCarrier N b l).card : ℝ)) +
        (1 / e)^(manuscriptBox i).length * (trimExceptions N b (seedEdges Q b) ((N : ℝ)^e)).card := by
  intro z
  let X := manuscriptTuples (z (227/50)) (z (353/100)) (z (29/10)) (z (61/25)) (z (11/5)) i
  let Y := seedSwitchTuples N Q b i
  let r := (manuscriptBox i).length
  let sl := P2EnhancedOrderedReciprocalBudget.coordinates r
  have hi' : i ∈ secondFunctionalMotherPrefixIndices := by
    obtain ⟨h9,h21⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  have hlen (l : List ℕ) (hl : l ∈ X) : l.length = r := (manuscript_switch_tuple_mem hl).1
  have hsl (l : List ℕ) (hl : l ∈ X) (j : Fin r) : sl l j ∈ l := by
    have h : j.val < l.length := by rw [hlen l hl]; exact j.isLt
    change l.getD j.val 0 ∈ l
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  have hdata (l : List ℕ) (hl : l ∈ X) (q : ℕ) (hq : q ∈ l) :
      q.Prime ∧ (N : ℝ)^e ≤ (q : ℝ) := by
    have h := (manuscript_switch_tuple_mem hl).2.2 q hq
    exact ⟨h.1,hz.trans h.2⟩
  have hprod (l : List ℕ) (h : ∀ q ∈ l, q.Prime ∧ (N : ℝ)^e ≤ (q : ℝ)) :
      Sifted 1 l.prod ((N : ℝ)^e) := by
    induction l with
    | nil => exact fun q hq _ _ hd => hq.ne_one (Nat.dvd_one.mp hd)
    | cons q l ih =>
      rw [List.prod_cons,sifted_mul_iff]
      exact ⟨sifted_prime_of_le (h q List.mem_cons_self).1 (h q List.mem_cons_self).2,
        ih (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩
  have htr := clean_switch_label_transfer hN he hb he' (seedEdges Q b) X Y sl List.prod
    (fun l => (l.getD (l.length-2) 0 : ℝ))
    (by
      intro l hl k hk h
      apply List.ext_getElem ((hlen l hl).trans (hlen k hk).symm)
      intro j hj hj'
      have h' := congrFun h ⟨j,by rwa [← hlen l hl]⟩
      change l.getD j 0 = k.getD j 0 at h'
      simpa only [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hj'] using h')
    (fun l hl => (hdata l hl _ (manuscript_switch_cutoff_mem hi' hl)).2)
    (fun l hl => hprod l (hdata l hl))
    (fun l hl j => ⟨(hdata l hl _ (hsl l hl j)).1,List.dvd_prod (hsl l hl j),
      (hdata l hl _ (hsl l hl j)).2⟩)
    (by
      intro l hl h
      apply closed_tail_mem_native hU hi hl
      intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
      have h' := h ⟨j,by rwa [← hlen l hl]⟩
      change (l.getD j 0).Coprime N ∧ (l.getD j 0 : ℝ) ∉ seedEdges Q b at h'
      simpa only [List.getD_eq_getElem _ _ hj] using h')
  refine htr.trans (add_le_add ?_ le_rfl)
  apply Finset.sum_le_sum
  intro l _
  have hs : cleanCarrier N b (b*l.prod) (l.getD (l.length-2) 0) ⊆ quotientCarrier N b l := by
    intro p hp
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    change p ∈ sieveCarrier N (b*l.prod) 1 _ at hp
    obtain ⟨hR,hp,hd,hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hR,hp,hd,fun q hq _ => hs q hq (Nat.coprime_one_right _)⟩
  unfold cleanCount
  exact_mod_cast Finset.card_le_card hs


/-- The complete untouched positive corner and tail enter the original
native counts, paying the original boundary exception set once per
occurrence. The error is in the parent Theta budget. -/
theorem eventually_cell_clean_corner_tail_le_native {n : ℕ} (E : ℕ × ℕ → Prop)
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
      (∑ t ∈ S, (seedCleanCornerCount N Q (fullPrefix t) +
        manuscriptWSeedFeedbackTail N (fullPrefix t) (cutoff Q (fullPrefix t)))) ≤
      gammaFiveCorner N Q D + gammaNineTwentyOne N Q D +
        epsilon * Theta N Q D (fun _ => 1) := by
  intro B p level hshort
  let e : ℝ := a / (227 / 50)
  let C : ℝ := 14 * (1 / e)^6 * (1/e + 7 + 1/Real.log 2)
  have he : 0 < e := by norm_num [e,a]
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨T,hT,hpay⟩ := power_log_error_budget 1 (C := C) (α := e)
    (ε := 2 * liuUniversalProduct * epsilon) hC he (mul_pos (mul_pos (by norm_num) liuUniversalProduct_pos) hepsilon)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowTop : Tendsto (fun N : ℕ => (N : ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨hprofile,hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop T, hlogTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hpowTop.eventually (eventually_ge_atTop (2 : ℝ))] with N hNT hlog hpow
  intro hEven Q S D
  have hN4 : 4 ≤ N := by omega
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  have hrow (t : Four) (ht : t ∈ S) :
      seedCleanCornerCount N Q (fullPrefix t) +
        manuscriptWSeedFeedbackTail N (fullPrefix t) (cutoff Q (fullPrefix t)) ≤
      gammaFiveCorner N Q {fullPrefix t} + gammaNineTwentyOne N Q {fullPrefix t} +
        epsilon * Theta N Q {fullPrefix t} (fun _ => 1) := by
    let b := fullPrefix t
    let z := cutoff Q b (227 / 50)
    let H := seedEdges Q b
    let V := (N : ℝ) / ((b : ℝ) * (N : ℝ)^e)
    let A := (trimExceptions N b H ((N : ℝ)^e)).card
    have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos)
    have hf := (cell_row_bounds hN E heta j ht hprofile hshort).1
    have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num)).trans_le hf
    have hz : (N : ℝ)^e ≤ z := pairCutoff_floor hN hf
    have hbN : b ≤ N := by
      exact_mod_cast ((one_lt_div (Nat.cast_pos.mpr hb)).mp hU).le.trans hQN
    have hsize : (b : ℝ) * (N : ℝ)^e ≤ N := by
      rw [mul_comm]
      exact ((le_div_iff₀ (Nat.cast_pos.mpr hb)).mp
        (hz.trans (Real.rpow_le_self_of_one_le hU.le (by norm_num)))).trans hQN
    have hold (q : ℕ) (hq : q ∈ b.primeFactors) : (N : ℝ)^e ≤ (q : ℝ) := by
      obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      change q ∣ ∏ k : Fin 4, slots t k at hqd
      obtain ⟨k,_,hqk⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (slots t)).mp hqd
      rw [(Nat.prime_dvd_prime_iff_eq hqP (slots_prime (hS ht) k)).mp hqk]
      exact (Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [e,a])).trans
        (joint_slot_floor hN (hS ht) k)
    have hH : (H.card : ℝ) ≤ 5 := by
      have hh : H.card ≤ 5 := by
        unfold H seedEdges
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))))
      exact_mod_cast hh
    have hA := trimExceptions_card_le H hN hb hbN he hold hsize hpow
    rw [mul_div_assoc] at hA
    change (A : ℝ) ≤ (1/e + Real.log N / Real.log 2 + 2 + (H.card : ℝ)) * V at hA
    have hcoef : 1/e + Real.log N / Real.log 2 + 2 + (H.card : ℝ) ≤
        (1/e + 7 + 1/Real.log 2) * Real.log N := by
      have hh := le_mul_of_one_le_right (show 0 ≤ 1/e + 7 by positivity) hlog
      calc
        _ ≤ (1/e + 7) + Real.log N / Real.log 2 := by linarith only [hH]
        _ ≤ (1/e + 7) * Real.log N + Real.log N / Real.log 2 := add_le_add hh le_rfl
        _ = _ := by ring
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    have hA' := hA.trans (mul_le_mul_of_nonneg_right hcoef hV)
    have hpowBound (r : ℕ) (hr : r ≤ 6) : (1/e)^r ≤ (1/e)^6 :=
      pow_le_pow_right₀ (by norm_num [e,a]) hr
    have hcorner := clean_corner_count_le_native hN4 hEven hb he hz
    have htail : manuscriptWSeedFeedbackTail N b (cutoff Q b) ≤ gammaNineTwentyOne N Q {b} +
        13 * (1/e)^6 * (A : ℝ) := by
      have hlist : (secondFunctionalMotherPrefixIndices.drop 2).Nodup := by decide
      have heq : (secondFunctionalMotherPrefixIndices.drop 2).toFinset = Finset.Icc 9 21 := by decide
      unfold manuscriptWSeedFeedbackTail
      rw [← List.sum_toFinset _ hlist,heq,gammaNineTwentyOne_eq_quotient_sum,Finset.sum_singleton]
      have hh (i : ℕ) (hi : i ∈ Finset.Icc 9 21) :
          manuscriptGamma N b (cutoff Q b (227/50)) (cutoff Q b (353/100)) (cutoff Q b (29/10))
            (cutoff Q b (61/25)) (cutoff Q b (11/5)) i ≤
          (∑ l ∈ seedSwitchTuples N Q b i, ((quotientCarrier N b l).card : ℝ)) +
            (1/e)^6 * (A : ℝ) := by
        have hr : (manuscriptBox i).length ≤ 6 := by
          obtain ⟨h9,h21⟩ := Finset.mem_Icc.mp hi
          interval_cases i <;> decide
        exact (clean_tail_word_le_native hN4 hEven hb he hU.le hi hz).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hpowBound _ hr) (Nat.cast_nonneg _)))
      have hh' := Finset.sum_le_sum hh
      have hcard : (Finset.Icc 9 21 : Finset ℕ).card = 13 := by decide
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_ofNat] at hh'
      exact hh'.trans_eq (by ring)
    have herror : 14 * (1/e)^6 * (A : ℝ) ≤ epsilon * Theta N Q {b} (fun _ => 1) := by
      have hscale := mul_le_mul_of_nonneg_left hA' (show 0 ≤ 14 * (1/e)^6 by positivity)
      have hpay' := mul_le_mul_of_nonneg_right (hpay N hNT) (show 0 ≤ 1/(b : ℝ) by positivity)
      have hth := Theta_lower hN4 Q {b} (fun _ => (1 : ℝ))
        (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb)
        (fun _ _ => zero_le_one)
        (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ ⟨hU,residual_level_le_N hb hQN⟩)
      simp only [Finset.sum_singleton] at hth
      rw [pow_one] at hpay'
      calc
        _ ≤ 14 * (1/e)^6 * ((1/e + 7 + 1/Real.log 2) * Real.log N * V) := hscale
        _ = (C * (N : ℝ) * Real.log N / (N : ℝ)^e) * (1/(b : ℝ)) := by
          dsimp only [C,V]; ring
        _ ≤ (2 * liuUniversalProduct * epsilon * (N : ℝ) / Real.log N ^ 2) * (1/(b : ℝ)) := hpay'
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hth hepsilon.le
          calc
            _ = epsilon * ((2 * liuUniversalProduct * (N : ℝ) / Real.log N ^ 2) * (1/(b : ℝ))) := by ring
            _ ≤ _ := hh
    change seedCleanCornerCount N Q b ≤ gammaFiveCorner N Q {b} + (1/e)^2 * (A : ℝ) at hcorner
    have hc := hcorner.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hpowBound 2 (by decide)) (Nat.cast_nonneg A)))
    change _ ≤ gammaFiveCorner N Q {b} + gammaNineTwentyOne N Q {b} + epsilon * Theta N Q {b} (fun _ => 1)
    linarith only [hc,htail,herror]
  have hh := Finset.sum_le_sum hrow
  have hcorner : (∑ t ∈ S, gammaFiveCorner N Q {fullPrefix t}) = gammaFiveCorner N Q D := by
    simp only [gammaFiveCorner, D, Finset.sum_singleton]
    rw [Finset.sum_image huniq]
  have htail : (∑ t ∈ S, gammaNineTwentyOne N Q {fullPrefix t}) = gammaNineTwentyOne N Q D := by
    simp only [gammaNineTwentyOne_eq_quotient_sum,D,Finset.sum_singleton]
    rw [Finset.sum_image huniq]
  have htheta : (∑ t ∈ S, Theta N Q {fullPrefix t} (fun _ => 1)) = Theta N Q D (fun _ => 1) := by
    simp only [Theta,D,Finset.sum_singleton,one_mul,Finset.mul_sum]
    rw [Finset.sum_image huniq]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,hcorner,htail,htheta] using hh


open P5U6CausalLevelGeometry (frozenSwitchNonunitMass frozenSwitchNonunitMass_cost_le
  manuscriptWSeedOrdinaryCost manuscriptWSeedOrdinaryCost_le_certified
  manuscriptWSeedMovingPairIntegral_eq_frozen)
open P5OriginalCoefficientArithmetic (K0)
open P2SeedOmegaLiteralFibre (omegaCap ordinaryTriangle ordinaryRectangle a1 a2)
open P2SeedOmegaLiteralFunctional (badMassLog switchCost)

set_option maxHeartbeats 1000000 in
/-- The complete signed remainder of the original seven-window feedback
substitution on a real F086 cell. All long AP terms and the actual A-line
density input remain visible. -/
theorem exists_cell_feedback_remainder_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve' : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    (∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (M N) (rho N) ≤ K0 * (singularSeries N / Real.log N)) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
      ∃ X₁ X₂ X₃ X₄ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ 0 < X₄ ∧
        ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        (∑ t ∈ S, seedFeedbackRemainder N Q (fullPrefix t)) ≤
          (5 * (1 - 20249 / 1000000) + epsilon) * Theta N Q D (fun _ => 1) -
          (seedExtractedSingletonMass N Q D + seedExtractedPairMass false N Q D +
            seedExtractedPairMass true N Q D) +
          (gammaOneLongAP N Q D X₁ - seedSingletonFeedbackLong N Q D beta X₂ +
            seedRetainedPairLong false N Q D X₃ + gammaFiveCornerSignedAP N Q S (M N) (rho N) +
            seedRetainedPairLong true N Q D X₄ + gammaNineTwentyOneSignedAP N Q S (M N) (rho N)) +
          reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA
  let pairs := (∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) +
    ordinaryTriangle a1 + ordinaryRectangle a1 a2
  let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
    ∑ i : Fin 3, singletonBase (227 / 50) (singletonArgs i)
  let corner := K0 * omegaCap * (227 / 50) / 4 * badMassLog
  let denom := 10 + |pairs| + K0
  have hK : 0 < K0 := by norm_num [K0]
  have hdenom : 0 < denom := by unfold denom; positivity
  let d := min 1 (epsilon / denom)
  have hd : 0 < d := lt_min zero_lt_one (div_pos hepsilon hdenom)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdε : d * denom ≤ epsilon := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  have hdp := mul_le_mul_of_nonneg_left (le_abs_self pairs) hd.le
  have hdd : d * d ≤ d := (mul_le_mul_of_nonneg_left hd₁ hd.le).trans_eq (mul_one _)
  have hbudget : base + 4 * d + (1 + d) * (pairs + 2 * d) + corner +
      K0 * (frozenSwitchNonunitMass + d) ≤ 5 * (1 - 20249 / 1000000) + epsilon := by
    have hcost : base + pairs + corner + switchCost ≤ 5 * (1 - 20249 / 1000000) :=
      by simpa only [manuscriptWSeedOrdinaryCost, base, pairs, corner, singletonArgs, add_assoc]
        using manuscriptWSeedOrdinaryCost_le_certified
    have hslack : 4 * d + (1 + d) * (pairs + 2 * d) - pairs + K0 * d ≤ epsilon := by
      dsimp only [denom] at hdε
      nlinarith only [hdε, hdp, hdd, hd.le]
    nlinarith only [hcost, frozenSwitchNonunitMass_cost_le, hslack]
  let r := reserve / 7
  have hr : 0 < r := by positivity
  obtain ⟨X₁,hX₁,hanchor⟩ := exists_cell_clean_anchors_upper E heta j hordinary d r hd hr hshort
  obtain ⟨beta,hβ,hβ8,hβlevel,hβfloor,X₂,hX₂,hneg⟩ :=
    exists_cell_negative_feedback_remainders_upper E heta j hordinary d r hd hr hshort
  obtain ⟨X₃,hX₃,hpair⟩ := exists_cell_positive_feedback_remainders_upper E heta j hordinary
    false d d r hd hd hr hshort
  obtain ⟨X₄,hX₄,hmove⟩ := exists_cell_positive_feedback_remainders_upper E heta j hordinary
    true d d r hd hd hr hshort
  have htransfer := eventually_cell_clean_corner_tail_le_native E heta j hordinary d hd hshort
  have hcorner := eventually_cell_gammaFiveCorner_le_compact_upper E heta j hordinary
    (h := h) (m := m) he hp hreserve r hr hshort
  have hcornerMass := eventually_cell_gammaFiveCornerMass_le_theta E heta j hordinary
    (d / K0) (div_pos hd hK) hshort
  have htail := eventually_cell_gammaNineTwentyOne_le_compact_upper E heta j hordinary
    (h := h) (m := m) he hp hreserve r hr hshort
  have hunit := eventually_cell_gammaNineTwentyOneMass_le_nonunit E heta j hordinary (r / K0)
    (div_pos hr hK) hshort
  have hbulk := eventually_cell_gammaNineTwentyOne_nonunit_le_frozen E heta j hordinary d hd hshort
  have hI : (∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i) =
      ordinaryTriangle a1 + ordinaryRectangle a1 a2 := by
    rw [Fin.sum_univ_two, manuscriptWSeedMovingPairIntegral_eq_frozen, manuscriptWSeedMovingPairIntegral_eq_frozen]
    rfl
  refine ⟨beta,hβ,hβ8,hβlevel,hβfloor,X₁,X₂,X₃,X₄,hX₁,hX₂,hX₃,hX₄,?_⟩
  filter_upwards [hanchor,hneg,hpair,hmove,htransfer,hcorner,hcornerMass,htail,hunit,hbulk,hA,
    eventually_ge_atTop (4 : ℕ)]
    with N hanchor hneg hpair hmove htransfer hcorner hcornerMass htail hunit hbulk hA hN4
  intro hEven Q S D
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hgeom (b : ℕ) (hb : b ∈ D) :
      0 < b ∧ 1 < Q / (b : ℝ) ∧ (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    have hf := (cell_row_bounds hN E heta j ht hprofile hshort).1
    refine ⟨Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos),
      (Real.one_lt_rpow hNr (by norm_num)).trans_le hf, ?_⟩
    apply (le_div_iff₀ (Real.log_pos hNr)).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hf
    rw [Real.log_rpow (zero_lt_one.trans hNr)] at hh
    exact hh
  have hTheta : 0 ≤ Theta N Q D (fun _ => 1) := by
    rcases D.eq_empty_or_nonempty with hD | hD
    · rw [hD]; simp [Theta]
    obtain ⟨b,hb⟩ := hD
    exact (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN4 Q D (fun _ => 1)
      (fun b hb => (hgeom b hb).1) (fun _ _ => zero_le_one)
      (fun b hb => (hgeom b hb).2.1) ⟨b,hb,zero_lt_one⟩).le
  have hpairMass (moving : Bool) : 0 ≤ seedExtractedPairMass moving N Q D := by
    unfold seedExtractedPairMass
    apply Finset.sum_nonneg
    intro b hb
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro x hx
    obtain ⟨hbpos,hU,hL⟩ := hgeom b hb
    have hmem := (Finset.mem_filter.mp hx).2
    have hprime₁ := hmem.1.1
    have hprime₂ := hmem.2.1.1
    have hh := pair_child_scope hN hbpos hU hL _ hx
    have hR : 1 < Q / ((b*x.1.val*x.2.val : ℕ) : ℝ) := hh.1
    have hpos := Nat.mul_pos (Nat.mul_pos hbpos hprime₁.pos) hprime₂.pos
    exact (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN4 Q {b*x.1.val*x.2.val} (fun _ => 1)
      (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hpos) (fun _ _ => zero_le_one)
      (fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hR)
      ⟨_,Finset.mem_singleton_self _,zero_lt_one⟩).le
  have hcornerPos : 0 ≤ gammaFiveCornerMass N Q S :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have htailPos : 0 ≤ gammaNineTwentyOneMass N Q S :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  have hcM := hcornerMass
  rw [wuSingularSeries_eq_liu N (by omega), ← currentChen_singularSeries_eq_liuSingularSeries] at hcM
  have hc : gammaFiveCornerMass N Q S * physicalDensitySum (M N) (rho N) ≤
      (corner + d) * Theta N Q D (fun _ => 1) := by
    calc
      _ ≤ gammaFiveCornerMass N Q S * (K0 * (singularSeries N / Real.log N)) :=
        mul_le_mul_of_nonneg_left (hA hEven) hcornerPos
      _ = K0 * ((singularSeries N / Real.log N) * gammaFiveCornerMass N Q S) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcM hK.le).trans_eq (by
        unfold corner; field_simp [hK.ne']; ring)
  have ht : gammaNineTwentyOneMass N Q S * physicalDensitySum (M N) (rho N) ≤
      K0 * (frozenSwitchNonunitMass + d) * Theta N Q D (fun _ => 1) + r * singularNormalization N := by
    have hh := mul_le_mul_of_nonneg_left hunit hK.le
    have hbb := mul_le_mul_of_nonneg_left hbulk hK.le
    calc
      _ ≤ gammaNineTwentyOneMass N Q S * (K0 * (singularSeries N / Real.log N)) :=
        mul_le_mul_of_nonneg_left (hA hEven) htailPos
      _ = K0 * ((singularSeries N / Real.log N) * gammaNineTwentyOneMass N Q S) := by ring
      _ ≤ _ := by
        have hscale : K0 * (r / K0 * singularNormalization N) = r * singularNormalization N := by
          field_simp [hK.ne']
        rw [mul_add,hscale] at hh
        linarith only [hh,hbb]
  have hbudget' := mul_le_mul_of_nonneg_right hbudget hTheta
  have hsub := mul_nonneg hd.le (add_nonneg (hpairMass false) (hpairMass true))
  have ha := hanchor hEven
  have hn := hneg hEven
  have ho := hpair hEven
  have hm := hmove hEven
  have htr := htransfer hEven
  have hc' := hcorner hEven
  have ht' := htail hEven
  simp only [Bool.false_eq_true,if_false] at ho
  simp only [if_true,add_zero] at hm
  rw [hI] at hm
  unfold seedFeedbackRemainder
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib] at ha htr
  dsimp only [base,pairs,corner,r,D,Q,S,M,rho,policy,level,p,B] at hbudget' hc ht ha hn ho hm htr hc' ht' hsub ⊢
  nlinarith only [hbudget',hc,ht,ha,hn,ho,hm,htr,hc',ht',hsub]


/-- The preceding seed counts on the seven *actual* feedback occurrences.
The original total level is unchanged; the modulus includes both marks. -/
def seedFeedbackSeedCount (N : ℕ) (Q : ℝ) (b : ℕ) : ℝ :=
  let C (r : Fin (N + 1) × Fin (N + 1)) :=
    let D := b * r.1.val * r.2.val
    literalCount N D (cutoff Q D (11 / 5))
  (∑ k : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b k, C r) +
    ∑ k : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b k, C r

/-- Exact child comparison for the preceding seed at any admitted descendant scale. -/
private theorem seed_feedback_count_le_seed_count {N b : ℕ} {Q amin : ℝ}
    (hN4 : 4 ≤ N) (he : Even N) (hb : 0 < b)
    (hU : 1 < Q / (b : ℝ))
    (hL : amin ≤ Real.log (Q / b) / Real.log (N : ℝ)) :
    seedFeedbackCount N Q b ≤ seedFeedbackSeedCount N Q b := by
  have hN : 1 < N := by omega
  unfold seedFeedbackCount seedFeedbackSeedCount
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r hr
    have hh := singleton_child_scope hN hb hU hL k hr
    exact cleanCount_le_literalCount_of_cutoff_le hN4 he hh.2.2.2
  · apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r hr
    have hh := pair_child_scope hN hb hU hL k hr
    exact cleanCount_le_literalCount_of_cutoff_le hN4 he hh.2.2.2.2

private theorem cell_feedback_count_le_seed_count {n N : ℕ} (hN4 : 4 ≤ N) (he : Even N)
    (E : ℕ × ℕ → Prop) {eta : ℚ} (heta : 0 < eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j) ≠ 0) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j)) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    seedFeedbackCount N Q b ≤ seedFeedbackSeedCount N Q b := by
  intro B p level hshort Q b
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  have hf := (cell_row_bounds hN E heta j ht (cell_level_bounds heta j hordinary).1 hshort).1
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num : (0 : ℝ) < 417/5000)).trans_le hf
  have hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ (Real.log_pos hNr)).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hf
    rw [Real.log_rpow (zero_lt_one.trans hNr)] at hh
    exact hh
  exact seed_feedback_count_le_seed_count hN4 he hb hU hL

/-- All seven occurrence masses, with the ordinary and moving labels
identified exactly with the signed remainder's three mass sums. -/
private theorem cell_feedback_extracted_mass_ge {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (5 * (13 / 100) : ℝ) * Theta N Q D (fun _ => 1) ≤
        seedExtractedSingletonMass N Q D + seedExtractedPairMass false N Q D +
          seedExtractedPairMass true N Q D := by
  intro B p level hshort
  filter_upwards [eventually_cell_feedback_mass_ge E heta j hordinary hshort] with N hmass
  intro he Q S D
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have huniq : Set.InjOn fullPrefix (S : Set Four) := prefix_injOn_joint.mono hS
  have htheta : Theta N Q D (fun _ => 1) =
      ∑ t ∈ S, Theta N Q {fullPrefix t} (fun _ => 1) := by
    simp only [Theta,D,Finset.sum_singleton,one_mul,Finset.mul_sum]
    rw [Finset.sum_image huniq]
  rw [htheta,Finset.mul_sum]
  unfold seedExtractedSingletonMass seedExtractedPairMass D
  simp only [Finset.sum_image huniq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hmass he t ht)
  let P (k : Fin 4) := ∑ r ∈ seedFeedbackPairs N Q (fullPrefix t) k,
    Theta N Q {fullPrefix t * r.1.val * r.2.val} (fun _ => 1)
  let A := ∑ k : Fin 3, ∑ r ∈ seedFeedbackSingles N Q (fullPrefix t) k,
    Theta N Q {fullPrefix t * r.1.val * r.2.val} (fun _ => 1)
  change (13 / 100 : ℝ) * Theta N Q {fullPrefix t} (fun _ => 1) * 5 ≤ A + ∑ k, P k at hh
  change _ ≤ (A + (∑ k : Fin 2, P (k.castLE (by decide : 2 ≤ 4)))) +
    (∑ k : Fin 2, P (Fin.natAdd 2 k))
  rw [Fin.sum_univ_four] at hh
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  change _ ≤ A + (P 0 + P 1) + (P 2 + P 3)
  linarith only [hh]

/-- One original weighted scalar update on an actual F086 short cell.
The preceding seed defect is an averaged statement on exactly the seven
labelled child families. The actual signed long AP terms of the parent
remain explicit; this theorem does not assert the preceding child defect
or their analytic payment. -/
theorem exists_cell_short_seed_feedback_step {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (J epsilon reserve : ℝ) (hJ : 0 ≤ J) (hepsilon : 0 < epsilon) (hreserve' : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    (∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (M N) (rho N) ≤ K0 * (singularSeries N / Real.log N)) →
    (∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      (∑ t ∈ S, seedFeedbackSeedCount N Q (fullPrefix t)) ≤
        (1 - J) * (seedExtractedSingletonMass N Q D + seedExtractedPairMass false N Q D +
          seedExtractedPairMass true N Q D)) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
      ∃ X₁ X₂ X₃ X₄ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ 0 < X₄ ∧
        ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (5 * (1 - (20249 / 1000000 + (13 / 100) * J)) + epsilon) * Theta N Q D (fun _ => 1) +
          (gammaOneLongAP N Q D X₁ - seedSingletonFeedbackLong N Q D beta X₂ +
            seedRetainedPairLong false N Q D X₃ + gammaFiveCornerSignedAP N Q S (M N) (rho N) +
            seedRetainedPairLong true N Q D X₄ + gammaNineTwentyOneSignedAP N Q S (M N) (rho N)) +
          reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA hchild
  obtain ⟨beta,hβ,hβ8,hβlevel,hβfloor,X₁,X₂,X₃,X₄,hX₁,hX₂,hX₃,hX₄,hrem⟩ :=
    exists_cell_feedback_remainder_upper E heta j hordinary (h := h) (m := m) he hp hreserve
      (epsilon / 2) reserve (half_pos hepsilon) hreserve' hshort hA
  have hsplit := eventually_cell_short_seed_feedback_split E heta j hordinary
    (epsilon / 2) (half_pos hepsilon) hshort
  have hmass := cell_feedback_extracted_mass_ge E heta j hordinary hshort
  refine ⟨beta,hβ,hβ8,hβlevel,hβfloor,X₁,X₂,X₃,X₄,hX₁,hX₂,hX₃,hX₄,?_⟩
  filter_upwards [hrem,hsplit,hmass,hchild,eventually_ge_atTop (4 : ℕ)] with N hrem hsplit hmass hchild hN4
  intro hEven Q S D
  have hc : (∑ t ∈ S, seedFeedbackCount N Q (fullPrefix t)) ≤
      ∑ t ∈ S, seedFeedbackSeedCount N Q (fullPrefix t) :=
    Finset.sum_le_sum (fun t ht => cell_feedback_count_le_seed_count hN4 hEven E heta j hordinary ht hshort)
  have hsplit' := hsplit hEven
  have hrem' := hrem hEven
  have hm := mul_le_mul_of_nonneg_left (hmass hEven) hJ
  have hchild' := hchild hEven
  simp only [Finset.sum_add_distrib] at hsplit'
  dsimp only [Q,S,D,level,B,p,M,rho,policy] at hc hsplit' hrem' hm hchild' ⊢
  linarith only [hc,hsplit',hrem',hm,hchild']


open P2OriginalSelectedIntegerPrefixSquares (IntegerSquareGates selectedPrimes remainingPrimes)
open P2OriginalSelectedNativeSmallExtension (appendUnselected append_unselected_same_cap)
open P2EnhancedLowerPrimeChildCarriers (physicalPrime)
open U1011OriginalSixteenArithmeticEligibility (fullSquare_rpow selectedSquare_rpow)

/-- A target-coprime actual marked prime cannot equal a short cutoff at
a rational total level. This is the same rational-power exclusion as
the original strict prime wall, applied to the complete marked product. -/
private theorem short_cutoff_ne_mark {N d q : ℕ} {ell : ℚ}
    (hN : 1 < N) (hd : 0 < d) (hq : q.Prime) (hc : q.Coprime N)
    (hR : 1 < (N : ℝ) ^ (ell : ℝ) / (d : ℝ)) :
    cutoff ((N : ℝ) ^ (ell : ℝ)) d (11 / 5) ≠ (q : ℝ) := by
  intro hEq
  let Q := (N : ℝ) ^ (ell : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hQ : 1 < Q := by
    have hh := (lt_div_iff₀ hdR).mp hR
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact hd1.trans_lt (by simpa only [one_mul] using hh)
  have hellR : 0 ≤ (ell : ℝ) := by
    by_contra! hn
    have hh := Real.rpow_le_rpow_of_exponent_le hNr.le hn.le
    rw [Real.rpow_zero] at hh
    exact (not_le_of_gt hQ) hh
  have hell : 0 ≤ ell := by exact_mod_cast hellR
  have hnum : 0 ≤ ell.num := Rat.num_nonneg.mpr hell
  have hden : (ell.den : ℝ) ≠ 0 := by exact_mod_cast ell.den_ne_zero
  have hcast : (ell : ℝ) = (ell.num.toNat : ℝ) / ell.den := by
    have hn : (ell.num.toNat : ℝ) = (ell.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    rw [Rat.cast_def,hn]
  change (Q / (d : ℝ)) ^ (1 / (11 / 5 : ℝ)) = (q : ℝ) at hEq
  have hpow : (q : ℝ)^11 = (Q / (d : ℝ))^5 := by
    calc
      _ = ((Q / (d : ℝ)) ^ (1 / (11 / 5 : ℝ))) ^ (11 : ℕ) := by rw [hEq]
      _ = (Q / (d : ℝ)) ^ ((1/(11/5:ℝ)) * ((11:ℕ):ℝ)) :=
        (Real.rpow_mul_natCast (zero_lt_one.trans hR).le _ _).symm
      _ = (Q / (d : ℝ)) ^ ((5 : ℕ) : ℝ) := by congr 1; norm_num
      _ = _ := Real.rpow_natCast _ _
  have hprod : (((d^5 * q^11 : ℕ) : ℝ)) = Q^5 := by
    push_cast
    rw [hpow, div_pow]
    field_simp [hdR.ne']
  have hnat : (d^5 * q^11)^ell.den = N^(5 * ell.num.toNat) := by
    have hExp : (ell : ℝ) * ((5 * ell.den : ℕ) : ℝ) = ((5 * ell.num.toNat : ℕ) : ℝ) := by
      rw [hcast]
      push_cast
      field_simp [hden]
    have hh : (((d^5 * q^11 : ℕ) : ℝ))^ell.den = (N : ℝ)^(5 * ell.num.toNat) := by
      calc
        _ = Q^(5*ell.den) := by rw [hprod,pow_mul]
        _ = (N : ℝ)^((ell : ℝ)*((5*ell.den:ℕ):ℝ)) :=
          (Real.rpow_mul_natCast hNp.le _ _).symm
        _ = _ := by rw [hExp,Real.rpow_natCast]
    exact_mod_cast hh
  have hqd : q ∣ (d^5 * q^11)^ell.den :=
    ((dvd_pow_self q (by decide : (11 : ℕ) ≠ 0)).trans
      (dvd_mul_left (q^11) (d^5))).trans (dvd_pow_self _ ell.den_ne_zero)
  rw [hnat] at hqd
  exact (hq.coprime_iff_not_dvd.mp hc) (hq.dvd_of_dvd_pow hqd)

/-- Convert the two genuine residual square inequalities to the integer
tail used by the existing full/selected-support compiler. -/
private theorem seed_two_prime_dwell {U : ℝ} {x y : ℕ}
    (hU : 1 < U) (hx : x.Prime) (hy : y.Prime)
    (hbig : 2 * (Real.log (y : ℝ) / Real.log U) ≤ 1)
    (hsmall : Real.log (y : ℝ) / Real.log U + 2 * (Real.log (x : ℝ) / Real.log U) ≤ 1) :
    actualDwellSupport U [y,x] := by
  have hlog := Real.log_pos hU
  have hxpos : 0 < (x : ℝ) := Nat.cast_pos.mpr hx.pos
  have hypos : 0 < (y : ℝ) := Nat.cast_pos.mpr hy.pos
  have hb : (y : ℝ)^2 ≤ U := by
    apply (Real.log_le_log_iff (pow_pos hypos 2) (zero_lt_one.trans hU)).mp
    rw [Real.log_pow]
    have hh := mul_le_mul_of_nonneg_right hbig hlog.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hlog.ne'] at hh
    exact_mod_cast hh
  have hs : (y : ℝ) * (x : ℝ)^2 ≤ U := by
    apply (Real.log_le_log_iff (mul_pos hypos (pow_pos hxpos 2)) (zero_lt_one.trans hU)).mp
    rw [Real.log_mul hypos.ne' (pow_ne_zero _ hxpos.ne'),Real.log_pow]
    have hh := mul_le_mul_of_nonneg_right hsmall hlog.le
    rw [one_mul,add_mul,div_mul_cancel₀ _ hlog.ne',mul_assoc,div_mul_cancel₀ _ hlog.ne'] at hh
    exact_mod_cast hh
  intro i hi
  have hi2 : i < 2 := by simpa using hi
  interval_cases i
  · simpa using hb
  · simpa using hs

/-- Actual recursive seed child admission. The old marks keep their
selected tags, and the two newly appended primes are unselected. All
seven occurrence labels are preserved by using the literal window
membership, not a freely chosen surrogate pair. This lemma can be
reapplied to the next actual word at the SAME rational total level. -/
theorem seed_feedback_child_admission {N : ℕ} (hN : 1 < N)
    (ell : ℚ) (old : List (ℕ × Bool)) (ceiling aPrev : ℝ)
    (hb : 0 < (old.map Prod.fst).prod)
    (hcop : (old.map Prod.fst).prod.Coprime N)
    (hfull : IntegerSquareGates N (ell : ℝ) 1 (old.map Prod.fst))
    (hselected : IntegerSquareGates N (ell : ℝ)
      (selectedPrimes old).prod (remainingPrimes old))
    (hU : 1 < (N : ℝ) ^ (ell : ℝ) / ((old.map Prod.fst).prod : ℝ))
    (hL : aPrev ≤ Real.log ((N : ℝ) ^ (ell : ℝ) / ((old.map Prod.fst).prod : ℝ)) / Real.log (N : ℝ))
    (hceiling : cutoff ((N : ℝ) ^ (ell : ℝ)) (old.map Prod.fst).prod (11 / 5) ≤ ceiling)
    (kind : Fin 3 ⊕ Fin 4) (r : Fin (N+1) × Fin (N+1))
    (hr : match kind with
      | .inl j => r ∈ seedFeedbackSingles N ((N : ℝ) ^ (ell : ℝ)) (old.map Prod.fst).prod j
      | .inr j => r ∈ seedFeedbackPairs N ((N : ℝ) ^ (ell : ℝ)) (old.map Prod.fst).prod j) :
    let Q := (N : ℝ) ^ (ell : ℝ)
    let b := (old.map Prod.fst).prod
    let d := b*r.1.val*r.2.val
    let small := match kind with | .inl _ => r.2.val | .inr _ => r.1.val
    let large := match kind with | .inl _ => r.1.val | .inr _ => r.2.val
    let next := appendUnselected old [large,small]
    small.Prime ∧ large.Prime ∧ small < large ∧ (large : ℝ) < ceiling ∧
      0 < d ∧ d.Coprime N ∧
      (next.map Prod.fst).prod = d ∧ selectedPrimes next = selectedPrimes old ∧
      IntegerSquareGates N (ell : ℝ) 1 (next.map Prod.fst) ∧
      IntegerSquareGates N (ell : ℝ) (selectedPrimes next).prod (remainingPrimes next) ∧
      1 < Q / (d : ℝ) ∧
      aPrev / 5 ≤ Real.log (Q / d) / Real.log (N : ℝ) ∧
      cutoff Q d (11 / 5) < (small : ℝ) := by
  intro Q b d small large next
  let U := Q / (b : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_pos hU
  have hU0 := zero_lt_one.trans hU
  have hdata :
      small.Prime ∧ large.Prime ∧ small.Coprime N ∧ large.Coprime N ∧
      Real.log (small : ℝ) / Real.log U < Real.log (large : ℝ) / Real.log U ∧
      Real.log (large : ℝ) / Real.log U < 1 / (11 / 5 : ℝ) ∧
      2 * (Real.log (large : ℝ) / Real.log U) ≤ 1 ∧
      Real.log (large : ℝ) / Real.log U + 2 * (Real.log (small : ℝ) / Real.log U) ≤ 1 ∧
      1 < Q / (d : ℝ) ∧ (N : ℝ) ^ (aPrev / (5 * (227 / 50))) ≤ cutoff Q d (227 / 50) ∧
      cutoff Q d (11 / 5) ≤ (small : ℝ) := by
    cases kind with
    | inl j =>
      have hm := (Finset.mem_filter.mp hr).2
      let x := pairPointAt U (r.1.val,r.2.val)
      have hu : x 0 ∈ Set.Ioo a0 (P2EnhancedSeedSingletonPrimitive.cap j) := hm.2.2.1
      have hv : x 1 < a0 := hm.2.2.2.2
      have huhi := hu.2.trans_le (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
      obtain ⟨hR,hpow,_,hcut⟩ := singleton_child_scope hN hb hU hL j hr
      change r.2.val.Prime ∧ r.1.val.Prime ∧ r.2.val.Coprime N ∧ r.1.val.Coprime N ∧
        x 1 < x 0 ∧ x 0 < 1/(11/5:ℝ) ∧ 2*x 0 ≤ 1 ∧ x 0+2*x 1 ≤ 1 ∧ _
      refine ⟨hm.2.1.1,hm.1.1,(Nat.coprime_mul_iff_right.mp hm.2.1.2).1,
        (Nat.coprime_mul_iff_right.mp hm.1.2).1,hv.trans hu.1,?_,?_,?_,hR,hpow,hcut⟩
      · norm_num; exact huhi
      · linarith only [huhi]
      · norm_num [a0] at hv
        linarith only [huhi,hv]
    | inr j =>
      have hm := (Finset.mem_filter.mp hr).2
      let x := pairPointAt U (r.1.val,r.2.val)
      have hx : x ∈ supportedPair j := hm.2.2
      obtain ⟨_,hord,hbig,hsmall⟩ := P5OriginalFeedbackDomains.W2PairDomain_gates parameters_geometry j hx.1
      have hgeom := P2EnhancedSeedSameQFeedbackGeometry.all_four_pair_sameQ
        (nu := 1) (T := 0) (L := 1) (chi := 1) (alpha := 2)
        (by norm_num) (by norm_num) (by norm_num [P2EnhancedSeedSingletonPrimitive.S]) le_rfl j hx
      have hmax : x 1 < 1/(11/5:ℝ) := by
        simpa only [one_mul,P2EnhancedSeedSingletonPrimitive.S] using hgeom.2.2.2.2.1
      obtain ⟨hR,hpow,hcut,_,_⟩ := pair_child_scope hN hb hU hL j hr
      exact ⟨hm.1.1,hm.2.1.1,(Nat.coprime_mul_iff_right.mp hm.1.2).1,
        (Nat.coprime_mul_iff_right.mp hm.2.1.2).1,hord,hmax,hbig.le,hsmall.le,hR,hpow,hcut⟩
  obtain ⟨hx,hy,hxc,hyc,hord,hmax,hbig,hsmall,hR,hpow,hcut⟩ := hdata
  have hxp : (0 : ℝ) < small := Nat.cast_pos.mpr hx.pos
  have hyp : (0 : ℝ) < large := Nat.cast_pos.mpr hy.pos
  have horder : small < large := by
    exact_mod_cast (Real.log_lt_log_iff hxp hyp).mp ((div_lt_div_iff_of_pos_right hlog).mp hord)
  have hlarge : (large : ℝ) < ceiling := by
    apply lt_of_lt_of_le _ hceiling
    change (large : ℝ) < U ^ (1/(11/5:ℝ))
    apply (Real.log_lt_log_iff hyp (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hU0]
    exact (div_lt_iff₀ hlog).mp hmax
  have hd : d = b*large*small := by cases kind <;> simp [d,large,small,Nat.mul_comm,Nat.mul_left_comm]
  have hdpos : 0 < d := hd.symm ▸ Nat.mul_pos (Nat.mul_pos hb hy.pos) hx.pos
  have hdc : d.Coprime N := hd.symm ▸ (hcop.mul_left hyc).mul_left hxc
  have hres := seed_two_prime_dwell hU hx hy hbig hsmall
  have hbudget : (b : ℝ) * U ≤ Q := by
    dsimp only [U]
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    rw [mul_comm (b : ℝ),div_mul_cancel₀ _ hb0]
  obtain ⟨hf,hs,hsel,hprod⟩ := append_unselected_same_cap (N := N) (cap := (ell : ℝ))
    old [large,small] hfull hselected hres hbudget
  have hprod' : (next.map Prod.fst).prod = d := by
    rw [hprod,hd]
    simp only [List.prod_cons,List.prod_nil,mul_one,Nat.mul_assoc]
    rfl
  have hfloor : aPrev / 5 ≤ Real.log (Q / d) / Real.log (N : ℝ) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hpow
    change Real.log ((N:ℝ) ^ (aPrev/(5*(227/50)))) ≤
      Real.log ((Q/(d:ℝ)) ^ (1/(227/50:ℝ))) at hlog
    rw [Real.log_rpow (zero_lt_one.trans hNr),Real.log_rpow (zero_lt_one.trans hR)] at hlog
    apply (le_div_iff₀ (Real.log_pos hNr)).mpr
    calc
      _ = (227 / 50 : ℝ) * ((aPrev / (5 * (227 / 50))) * Real.log (N : ℝ)) := by ring
      _ ≤ (227 / 50 : ℝ) * ((1 / (227 / 50)) * Real.log (Q / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = _ := by ring
  exact ⟨hx,hy,horder,hlarge,hdpos,hdc,hprod' ,hsel,hf,hs,hR,hfloor,
    lt_of_le_of_ne hcut (short_cutoff_ne_mark hN hdpos hx hxc hR)⟩


open U1011OriginalSixteenStaticNativeCompiler (boxPolicy_certificate)

/-- The literal root tags of the original F086 policy. In the W branch
Selected is false by its original definition; no new mask is chosen. -/
def seedRootMarkedSlots (p : Policy) (t : Four) : List (ℕ × Bool) :=
  [(slots t 0, decide (Selected p 0)), (slots t 1, decide (Selected p 1)),
   (slots t 2, decide (Selected p 2)), (slots t 3, decide (Selected p 3))]

/-- The real ordinary four-prefix cell supplies the initial state of the
same-cap recursive seed admission, including its exact selected product,
the original two square lists and the strict comparison ceiling. -/
theorem cell_short_seed_root_admission {n N : ℕ} (hN : 1 < N)
    (E : ℕ × ℕ → Prop) {eta : ℚ} (heta : 0 < eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j) ≠ 0) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j)) :
    let B := gridBox n j
    let p := boxPolicy B
    let ell : ℚ := nu p B eta - 20 * delta p B eta
    let Q := (N : ℝ) ^ (ell : ℝ)
    let old := seedRootMarkedSlots p t
    let b := (old.map Prod.fst).prod
    (ell : ℝ) - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    b = fullPrefix t ∧ (selectedPrimes old).prod = selectedProduct p t ∧
      0 < b ∧ b.Coprime N ∧
      IntegerSquareGates N (ell : ℝ) 1 (old.map Prod.fst) ∧
      IntegerSquareGates N (ell : ℝ) (selectedPrimes old).prod (remainingPrimes old) ∧
      1 < Q / (b : ℝ) ∧ (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ) ∧
      cutoff Q b (11 / 5) < (slots t 3 : ℝ) := by
  intro B p ell Q old b hshort
  have hell : (ell : ℝ) = (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) := by
    unfold ell
    push_cast
    rfl
  have hshort' : (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ) -
      (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) := hell ▸ hshort
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hbox := cell_subset_closed_box n j (Finset.mem_filter.mp ht).2
  have hvalid : B.Valid := gridBox_valid n j
  have hpositive : 0 < B.lo 3 := gridBox_lower_positive n j 3
  have htest := (boxPolicy_certificate B hordinary).2
  have hδ : 0 < (delta p B eta : ℝ) :=
    Rat.cast_pos.mpr (rational_parameters p B eta hvalid hpositive htest heta).2.2.1
  have hm := whole_box_nearcap_margins p B eta hvalid hpositive htest heta (coordinates N t) hbox
  have hprod : b = fullPrefix t := by
    simp [b,old,seedRootMarkedSlots,fullPrefix,Fin.prod_univ_four,Nat.mul_assoc]
  have hb : 0 < b := hprod.symm ▸ Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  have hcop : b.Coprime N := hprod.symm ▸ subproduct_coprime_target hs Finset.univ
  have hfg (i : Fin 4) :
      (prefixProduct i t : ℝ) * (slots t i : ℝ)^2 ≤ Q := by
    rw [← fullSquare_rpow hN hs i]
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    rw [hell]
    linarith only [hm.2.2.2.1 i,hδ]
  have hsg (i : Fin 4) (hi : ¬Selected p i) :
      (selectedProduct p t : ℝ) * (earlierRemainderProduct p i t : ℝ) * (slots t i : ℝ)^2 ≤ Q := by
    rw [← selectedSquare_rpow hN hs p i]
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    rw [hell]
    by_cases h15 : p.val < 15
    · have hh : ∀ j : Fin 4, ¬ Selected p j →
          selectedSquare p j (coordinates N t) + 64 * (delta p B eta : ℝ) ≤ (nu p B eta : ℝ) := by
        simpa only [if_pos h15] using hm.2.2.2.2
      linarith only [hh i hi,hδ]
    · have heq : selectedSquare p i (coordinates N t) = fullSquare i (coordinates N t) := by
        simp [selectedSquare, selectedMass, fullSquare, Selected, h15]
      rw [heq]
      linarith only [hm.2.2.2.1 i,hδ]
  have hfull : IntegerSquareGates N (ell : ℝ) 1 (old.map Prod.fst) := by
    have h0 := hfg 0
    have h1 := hfg 1
    have h2 := hfg 2
    have h3 := hfg 3
    simp [prefixProduct,prefixIndices,Finset.prod_filter,Fin.prod_univ_four,Nat.cast_mul,mul_assoc] at h0 h1 h2 h3
    simpa [old,seedRootMarkedSlots,IntegerSquareGates,Nat.cast_mul,mul_assoc] using
      And.intro h0 (And.intro h1 (And.intro h2 h3))
  have hsel : (selectedPrimes old).prod = selectedProduct p t ∧
      IntegerSquareGates N (ell : ℝ) (selectedPrimes old).prod (remainingPrimes old) := by
    have h0 := hsg 0
    have h1 := hsg 1
    have h2 := hsg 2
    have h3 := hsg 3
    by_cases hs0 : Selected p 0 <;> by_cases hs1 : Selected p 1 <;>
      by_cases hs2 : Selected p 2 <;> by_cases hs3 : Selected p 3
    all_goals
      simp [old,seedRootMarkedSlots,selectedPrimes,remainingPrimes,IntegerSquareGates,
        selectedProduct,selectedIndices,earlierRemainderProduct,earlierRemainderIndices,
        Finset.prod_filter,Fin.prod_univ_four,hs0,hs1,hs2,hs3,Nat.cast_mul,mul_assoc,Q] at h0 h1 h2 h3 ⊢
    all_goals tauto
  have hrow := cell_row_bounds hN E heta j ht (cell_level_bounds heta j hordinary).1 hshort'
  have hf : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / (b : ℝ) := by
    rw [hprod]
    simpa only [Q,hell] using hrow.1
  have hU : 1 < Q / (b : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le hf
  have hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ (Real.log_pos hNr)).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hf
    rw [Real.log_rpow (zero_lt_one.trans hNr)] at hh
    exact hh
  have hcut : cutoff Q b (11 / 5) ≤ (slots t 3 : ℝ) := by
    rw [hprod]
    exact (show cutoff Q (fullPrefix t) (11/5) ≤ U1011OriginalSixteenJointNearCapCompiler.rowZ p B eta N from by
      simpa only [Q,hell] using hrow.2.2).trans hrow.2.1
  have hpc : (slots t 3).Coprime N := (mem_chenAdditivePrimeCarrier.mp (slots_carrier hs 3)).2.2
  exact ⟨hprod,hsel.1,hb,hcop,hfull,hsel.2,hU,hL,
    lt_of_le_of_ne hcut (short_cutoff_ne_mark hN hb (slots_prime hs 3) hpc hU)⟩


/-- Summation over the seven actual feedback occurrences. In particular
the same child product in different windows is counted with multiplicity. -/
def seedFeedbackSum (N : ℕ) (Q : ℝ) (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b k, f (b*r.1.val*r.2.val)) +
    ∑ k : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b k, f (b*r.1.val*r.2.val)

/-- The original twenty-one count comparison and feedback mean at a
common threshold for genuine descendant scales, not a new integral.
The short comparison is below every actual prime of the marked word. -/
theorem eventually_seed_literal_feedback_and_mass {amin epsilon : ℝ}
    (hmin : 0 < amin) (hmax : amin ≤ 1) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (b : ℕ) (Q : ℝ),
      Q ≤ N → 0 < b → 1 < Q / (b : ℝ) →
      Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc amin 1 →
      (∀ p : ℕ, p.Prime → p ∣ b → cutoff Q b (11/5) ≤ (p : ℝ)) →
      5 * literalCount N b (cutoff Q b (11/5)) ≤
        seedFeedbackRemainder N Q b + seedFeedbackSeedCount N Q b +
          epsilon * Theta N Q {b} (fun _ => 1) ∧
      (5 * (13/100) : ℝ) * Theta N Q {b} (fun _ => 1) ≤
        seedFeedbackSum N Q b (fun d => Theta N Q {d} (fun _ => 1)) := by
  let e := amin / (227 / 50)
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨T,hT,hcmp⟩ := P2EnhancedTwentyOneManuscript.twentyOne_manuscript_comparison_on_labels
    (ι := Unit) he hepsilon
  filter_upwards [eventually_ge_atTop T,
    eventually_seed_feedback_mass_ge_of_residual_floor hmin hmax] with N hNT hmass
  intro hEven b Q hQN hb hU hl hfloor
  have hN4 := hT.trans hNT
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hNr
  have hU0 := zero_lt_one.trans hU
  have hpw : (N : ℝ)^e ≤ cutoff Q b (227/50) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
      (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hNr),Real.log_rpow hU0]
    have hh := (le_div_iff₀ hlogN).mp hl.1
    calc
      _ = (1/(227/50:ℝ)) * (amin * Real.log (N:ℝ)) := by dsimp only [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hprimes (p : ℕ) (hp : p ∈ b.primeFactors) : (N : ℝ)^e ≤ (p : ℝ) := by
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hpw.trans ((P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU.le).1.trans
      ((P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU.le).2.1.trans
      ((P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU.le).2.2.1.trans
      ((P2EnhancedTwentyOneSameQWeighted.cutoff_order Q b hU.le).2.2.2.trans
        (hfloor p hpP hpd)))))
  have hlogfloor (p : ℕ) (hp : p.Prime) (hpd : p ∣ b) :
      (Real.log (Q / b) / Real.log (N : ℝ)) / (11/5) ≤ physicalPrime N p := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) (hfloor p hp hpd)
    rw [Real.log_rpow hU0] at hh
    unfold physicalPrime
    rw [div_right_comm]
    apply (div_le_div_iff_of_pos_right hlogN).mpr
    linarith only [hh]
  have hc := hcmp N hNT hEven Q {()} (fun _ => b) (fun _ => 1)
    (11/5) (227/50) (353/100) (29/10) (61/25) hQN
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => hb) (fun _ _ => zero_le_one) (fun _ _ => hU)
    (fun _ _ => hprimes) (fun _ _ => hpw)
  have hclean : 5 * literalCount N b (cutoff Q b (11/5)) ≤
      manuscriptWSeedChildTwentyOne N b Q + epsilon * Theta N Q {b} (fun _ => 1) := by
    simpa only [Finset.sum_singleton,one_mul,manuscriptWSeedChildTwentyOne,Theta] using hc
  have hcc := seed_feedback_count_le_seed_count hN4 hEven hb hU hl.1
  rw [seed_twentyOne_feedback_split hU] at hclean
  refine ⟨hclean.trans (add_le_add (add_le_add le_rfl hcc) le_rfl),?_⟩
  have hh := (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mp (hmass hEven b Q hb hU hl hlogfloor)
  unfold seedFeedbackSum
  linarith only [hh]

/-- Each of the actual seven child occurrences has its inherited prime
floor at the SAME total level. The previously certified child cutoff
and remaining level are used; no new child-selection test is inserted. -/
private theorem seed_descendant_scope {N b : ℕ} {Q amin : ℝ}
    (hN : 1 < N) (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hl : Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc amin 1)
    (hfloor : ∀ p : ℕ, p.Prime → p ∣ b → cutoff Q b (11/5) ≤ (p : ℝ))
    (r : Fin (N+1) × Fin (N+1))
    (hr : (∃ k, r ∈ seedFeedbackSingles N Q b k) ∨
      (∃ k, r ∈ seedFeedbackPairs N Q b k)) :
    let d := b*r.1.val*r.2.val
    0 < d ∧ 1 < Q / (d : ℝ) ∧
      Real.log (Q / d) / Real.log (N : ℝ) ∈ Set.Icc (amin/5) 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ d → cutoff Q d (11/5) ≤ (p : ℝ)) := by
  intro d
  have hNreal : (1:ℝ)<N := by exact_mod_cast hN
  have hlogN := Real.log_pos hNreal
  have hdata : r.1.val.Prime ∧ r.2.val.Prime ∧
      1 < Q / (d : ℝ) ∧
      (N : ℝ)^(amin/(5*(227/50))) ≤ cutoff Q d (227/50) ∧
      cutoff Q d (11/5) ≤ (r.1.val : ℝ) ∧ cutoff Q d (11/5) ≤ (r.2.val : ℝ) := by
    rcases hr with ⟨k,hk⟩ | ⟨k,hk⟩
    · have hm := (Finset.mem_filter.mp hk).2
      exact ⟨hm.1.1,hm.2.1.1,singleton_child_scope hN hb hU hl.1 k hk⟩
    · have hm := (Finset.mem_filter.mp hk).2
      obtain ⟨hR,hpow,hx,hy,_⟩ := pair_child_scope hN hb hU hl.1 k hk
      exact ⟨hm.1.1,hm.2.1.1,hR,hpow,hx,hy⟩
  obtain ⟨hx,hy,hR,hpow,hxcut,hycut⟩ := hdata
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hb hx.pos) hy.pos
  have hbd : b ≤ d :=
    (Nat.le_mul_of_pos_right b hx.pos).trans (Nat.le_mul_of_pos_right _ hy.pos)
  have hQ0 : 0 ≤ Q := by
    have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hb)).mp hU
    exact (Nat.cast_nonneg b).trans (by simpa only [one_mul] using hh.le)
  have hres : Q / (d : ℝ) ≤ Q / (b : ℝ) :=
    div_le_div_of_nonneg_left hQ0 (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hbd)
  have hLlo : amin/5 ≤ Real.log (Q / d) / Real.log (N : ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNreal) _) hpow
    change Real.log ((N:ℝ)^(amin/(5*(227/50)))) ≤
      Real.log ((Q/(d:ℝ)) ^ (1/(227/50:ℝ))) at hh
    rw [Real.log_rpow (zero_lt_one.trans hNreal),Real.log_rpow (zero_lt_one.trans hR)] at hh
    apply (le_div_iff₀ hlogN).mpr
    calc
      _ = (227/50:ℝ) * (amin/(5*(227/50)) * Real.log (N:ℝ)) := by ring
      _ ≤ (227/50:ℝ) * (1/(227/50) * Real.log (Q/(d:ℝ))) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hLhi : Real.log (Q / d) / Real.log (N : ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans hR) hres) hlogN.le).trans hl.2
  refine ⟨hd,hR,⟨hLlo,hLhi⟩,?_⟩
  intro p hp hpd
  change p ∣ b*r.1.val*r.2.val at hpd
  rcases hp.dvd_mul.mp hpd with hp' | hp'
  · rcases hp.dvd_mul.mp hp' with hb' | hr'
    · exact (Real.rpow_le_rpow (zero_le_one.trans hR.le) hres
        (by norm_num : (0:ℝ) ≤ 1/(11/5))).trans (hfloor p hp hb')
    · rw [((Nat.dvd_prime hx).mp hr').resolve_left hp.ne_one]
      exact hxcut
  · rw [((Nat.dvd_prime hy).mp hp').resolve_left hp.ne_one]
    exact hycut

/-- A common threshold works on the ACTUAL next-generation seven-window
average. Both the exact next signed remainder and its next seed counts
are retained. The 13/100 credit on the child family is not a pointwise
defect assumption. -/
theorem eventually_seed_descendant_feedback_average {amin epsilon : ℝ}
    (hmin : 0 < amin) (hmax : amin ≤ 1) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (b : ℕ) (Q : ℝ),
      Q ≤ N → 0 < b → 1 < Q / (b : ℝ) →
      Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc amin 1 →
      (∀ p : ℕ, p.Prime → p ∣ b → cutoff Q b (11/5) ≤ (p : ℝ)) →
      5 * seedFeedbackSeedCount N Q b ≤
        seedFeedbackSum N Q b (fun d => seedFeedbackRemainder N Q d +
          seedFeedbackSeedCount N Q d + epsilon * Theta N Q {d} (fun _ => 1)) ∧
      (5 * (13/100) : ℝ) * seedFeedbackSum N Q b
          (fun d => Theta N Q {d} (fun _ => 1)) ≤
        seedFeedbackSum N Q b (fun d => seedFeedbackSum N Q d
          (fun k => Theta N Q {k} (fun _ => 1))) := by
  filter_upwards [eventually_ge_atTop (4:ℕ),
    eventually_seed_literal_feedback_and_mass (amin := amin/5)
      (by positivity) (by linarith only [hmax]) hepsilon] with N hN hstep
  intro hEven b Q hQN hb hU hl hfloor
  have hN1 : 1 < N := by omega
  have hc (r : Fin (N+1) × Fin (N+1))
      (hr : (∃ k, r ∈ seedFeedbackSingles N Q b k) ∨
        (∃ k, r ∈ seedFeedbackPairs N Q b k)) :=
    seed_descendant_scope hN1 hb hU hl hfloor r hr
  constructor
  · unfold seedFeedbackSeedCount seedFeedbackSum
    simp only [mul_add,Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hd,hR,hL,hf⟩ := hc r (Or.inl ⟨k,hr⟩)
      exact (hstep hEven _ Q hQN hd hR hL hf).1
    · apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hd,hR,hL,hf⟩ := hc r (Or.inr ⟨k,hr⟩)
      exact (hstep hEven _ Q hQN hd hR hL hf).1
  · unfold seedFeedbackSum
    simp only [mul_add,Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hd,hR,hL,hf⟩ := hc r (Or.inl ⟨k,hr⟩)
      exact (hstep hEven _ Q hQN hd hR hL hf).2
    · apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hd,hR,hL,hf⟩ := hc r (Or.inr ⟨k,hr⟩)
      exact (hstep hEven _ Q hQN hd hR hL hf).2


end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
