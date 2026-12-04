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


open P5U6CausalLevelGeometry (pairResidualLog cleanCount_le_literalCount_of_cutoff_le)
open P2EnhancedSeedSingletonPrimitive (a0)

/-- The existing child comparison is applied at the actual residual scale.
The residual fraction and the two prime bounds are exactly the original
supported windows' inequalities. -/
private theorem child_scope {N b : ℕ} {Q : ℝ} {r : Fin (N + 1) × Fin (N + 1)}
    (hN : 1 < N) (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ))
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
      (N : ℝ) ^ (417 / 5000 / (5 * (227 / 50)) : ℝ) ≤ cutoff Q D (227 / 50) ∧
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
  have hscaled : (417 / 5000 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Q / (D : ℝ)) := by
    rw [hlog]
    have hh := (le_div_iff₀ hlogN).mp hL
    have hcc : (1 / 5 : ℝ) ≤ c := hrem
    nlinarith only [mul_le_mul_of_nonneg_left hcc hlogU.le, hh]
  have hpow : (N : ℝ) ^ (417 / 5000 / (5 * (227 / 50)) : ℝ) ≤ cutoff Q D (227 / 50) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
      (Real.rpow_pos_of_pos hR0 _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hNr), Real.log_rpow hR0]
    linarith only [hscaled]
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
private theorem singleton_child_scope {N b : ℕ} {Q : ℝ} (hN : 1 < N)
    (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ))
    (j : Fin 3) {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ seedFeedbackSingles N Q b j) :
    let D := b * r.1.val * r.2.val
    1 < Q / (D : ℝ) ∧
      (N : ℝ) ^ (417 / 5000 / (5 * (227 / 50)) : ℝ) ≤ cutoff Q D (227 / 50) ∧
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
private theorem pair_child_scope {N b : ℕ} {Q : ℝ} (hN : 1 < N)
    (hb : 0 < b) (hU : 1 < Q / (b : ℝ))
    (hL : (417 / 5000 : ℝ) ≤ Real.log (Q / b) / Real.log (N : ℝ))
    (j : Fin 4) {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ seedFeedbackPairs N Q b j) :
    let D := b * r.1.val * r.2.val
    1 < Q / (D : ℝ) ∧
      (N : ℝ) ^ (417 / 5000 / (5 * (227 / 50)) : ℝ) ≤ cutoff Q D (227 / 50) ∧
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


end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
