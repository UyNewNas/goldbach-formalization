import ImbalancedChen.P2EnhancedTwentyOneTrimError

/-!
Terms 7 and 8 use the open pair regions. The remaining switched terms
use the manuscript's closed ordered boxes, each counted once.
-/

namespace ImbalancedChen.P2EnhancedTwentyOneManuscriptWords

noncomputable section

open Finset Wu2008DoubleSieve
open P2EnhancedLiteralSieveError P2EnhancedLiteralTwentyOneTerms
open P2EnhancedTwentyOneTrimError P2EnhancedOrderedReciprocalBudget
open scoped Classical

/-- An interval of consecutive bands for each successive selected slot.
A pair (i,j) spans physical edges i through j+1. -/
def manuscriptBox : ℕ → List (ℕ × ℕ)
  | 7 => [(0,0), (0,0)]
  | 8 => [(0,0), (1,1)]
  | 9 => [(1,2), (1,2), (1,2)]
  | 10 => [(1,1), (1,1), (2,3)]
  | 11 => [(1,1), (2,2), (2,2)]
  | 12 => [(0,0), (0,0), (3,3)]
  | 13 => [(0,0), (1,1), (2,3)]
  | 14 => [(0,0), (2,3), (2,3)]
  | 15 => [(1,1), (2,2), (3,3)]
  | 16 => [(2,2), (2,2), (2,2), (2,2)]
  | 17 => [(2,2), (2,2), (2,2), (3,3)]
  | 18 => [(2,2), (2,2), (3,3), (3,3)]
  | 19 => [(1,1), (3,3), (3,3), (3,3)]
  | 20 => [(2,2), (3,3), (3,3), (3,3), (3,3)]
  | 21 => [(3,3), (3,3), (3,3), (3,3), (3,3), (3,3)]
  | _ => []

def edge (a b c e f : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then e else f

private theorem edge_mono {a b c e f : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) :
    Monotone (edge a b c e f) := by
  intro i j hij
  unfold edge
  split_ifs <;> first | omega | linarith

private theorem edge_mem (a b c e f : ℝ) (j : ℕ) :
    edge a b c e f j ∈ ({a,b,c,e,f} : Finset ℝ) := by
  unfold edge
  split_ifs <;> simp

private theorem colour_in_edges {a b c e f : ℝ} {p : ℕ}
    (ha : a ≤ (p : ℝ)) (hf : (p : ℝ) < f) :
    edge a b c e f (secondFunctionalMotherColour b c e p) ≤ (p : ℝ) ∧
      (p : ℝ) < edge a b c e f (secondFunctionalMotherColour b c e p + 1) := by
  by_cases hb : (p : ℝ) < b
  · rw [secondFunctionalMotherColour, if_pos hb]
    exact ⟨ha, hb⟩
  by_cases hc : (p : ℝ) < c
  · rw [secondFunctionalMotherColour, if_neg hb, if_pos hc]
    exact ⟨le_of_not_gt hb, hc⟩
  by_cases he : (p : ℝ) < e
  · rw [secondFunctionalMotherColour, if_neg hb, if_neg hc, if_pos he]
    exact ⟨le_of_not_gt hc, he⟩
  rw [secondFunctionalMotherColour, if_neg hb, if_neg hc, if_neg he]
  exact ⟨le_of_not_gt he, hf⟩

private theorem index_bounds {i : ℕ} (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    7 ≤ i ∧ i ≤ 21 := by
  simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

private theorem word_fits {i : ℕ} (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    ∀ cs ∈ secondFunctionalMotherGammaWords i,
      List.Forall₂ (fun k (I : ℕ × ℕ) => I.1 ≤ k ∧ k ≤ I.2) cs (manuscriptBox i) := by
  obtain ⟨hlo, hhi⟩ := index_bounds hi
  interval_cases i <;>
    simp [secondFunctionalMotherGammaWords, manuscriptBox]

private theorem words_nodup {i : ℕ} (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    (secondFunctionalMotherGammaWords i).Nodup := by
  obtain ⟨hlo, hhi⟩ := index_bounds hi
  interval_cases i <;> decide

private theorem box_length_ge_two {i : ℕ} (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    2 ≤ (manuscriptBox i).length := by
  obtain ⟨hlo, hhi⟩ := index_bounds hi
  interval_cases i <;> decide

/-- The exact positive switched domain, with no duplication at a band
boundary. The first two rows are open as in D7 and D8. -/
def manuscriptTuples (a b c e f : ℝ) (i : ℕ) : Finset (List ℕ) :=
  (secondFunctionalMotherTuples (primeWindow 1 a (f+1)) (manuscriptBox i).length).filter
    (fun l : List ℕ => List.Forall₂ (fun (q : ℕ) (I : ℕ × ℕ) =>
      if i ≤ 8 then
        edge a b c e f I.1 < (q : ℝ) ∧ (q : ℝ) < edge a b c e f (I.2+1)
      else
        edge a b c e f I.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ edge a b c e f (I.2+1))
      l (manuscriptBox i))

def manuscriptGamma (N d : ℕ) (a b c e f : ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ manuscriptTuples a b c e f i,
    cleanCount N d (d * l.prod) (l.getD (l.length - 2) 0)

def manuscriptSwitched (N d : ℕ) (a b c e f : ℝ) : ℝ :=
  (secondFunctionalMotherPrefixIndices.map (manuscriptGamma N d a b c e f)).sum

private def rawTuples (a b c e f : ℝ) (i : ℕ) : Finset (List ℕ) :=
  (secondFunctionalMotherTuples (primeWindow 1 a f) (manuscriptBox i).length).filter
    (fun l => l.map (secondFunctionalMotherColour b c e) ∈ secondFunctionalMotherGammaWords i)

private theorem raw_words_eq_sum {N d i : ℕ} {a b c e f : ℝ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    ((secondFunctionalMotherGammaWords i).map (literalWord N d a b c e f)).sum =
      ∑ l ∈ rawTuples a b c e f i, literalCount N (d * l.prod) (l.getD (l.length - 2) 0) := by
  let W := secondFunctionalMotherGammaWords i
  let P := secondFunctionalMotherTuples (primeWindow 1 a f) (manuscriptBox i).length
  let F := fun l : List ℕ => literalCount N (d * l.prod) (l.getD (l.length - 2) 0)
  let colour := secondFunctionalMotherColour b c e
  rw [← List.sum_toFinset _ (words_nodup hi)]
  have hsum : (∑ cs ∈ W.toFinset, literalWord N d a b c e f cs) =
      ∑ cs ∈ W.toFinset, ∑ l ∈ P, if l.map colour = cs then F l else 0 := by
    apply sum_congr rfl
    intro cs hcs
    unfold literalWord
    dsimp only [P, F, colour]
    rw [(word_fits hi cs (List.mem_toFinset.mp hcs)).length_eq]
  change (∑ cs ∈ W.toFinset, literalWord N d a b c e f cs) = _
  rw [hsum, sum_comm]
  unfold rawTuples
  rw [sum_filter]
  apply sum_congr rfl
  intro l hl
  simp only [sum_ite_eq, List.mem_toFinset, W, F, colour]

private theorem raw_in_manuscript {i : ℕ} {a b c e f : ℝ} {l : List ℕ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hl : l ∈ rawTuples a b c e f i)
    (hend : i ≤ 8 → ∀ q ∈ l, (q : ℝ) ∉ ({a,b,c,e,f} : Finset ℝ)) :
    l ∈ manuscriptTuples a b c e f i := by
  let r := (manuscriptBox i).length
  have hl' := mem_filter.mp hl
  obtain ⟨hlen, hsorted, hp⟩ := (secondFunctionalMother_tuple_mem _ r _).mp hl'.1
  have hW := word_fits hi _ hl'.2
  refine mem_filter.mpr ⟨(secondFunctionalMother_tuple_mem _ r _).mpr
    ⟨hlen, hsorted, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨hq', hcop, ha, hf⟩ := mem_primeWindow.mp (hp q hq)
    exact mem_primeWindow.mpr ⟨hq', hcop, ha, by linarith⟩
  · rw [List.forall₂_map_left_iff] at hW
    rw [List.forall₂_iff_get] at hW ⊢
    refine ⟨hlen, fun j hj hj' => ?_⟩
    let q := l.get ⟨j,hj⟩
    let I := (manuscriptBox i).get ⟨j,hj'⟩
    have hmem : q ∈ l := List.get_mem l _
    have hfit := hW.2 j hj hj'
    obtain ⟨_, _, ha, hf⟩ := mem_primeWindow.mp (hp q hmem)
    have hcut := colour_in_edges (b := b) (c := c) (e := e) ha hf
    have hm := edge_mono hab hbc hce hef
    have hlo : edge a b c e f I.1 ≤ (q : ℝ) := (hm hfit.1).trans hcut.1
    have hhi : (q : ℝ) < edge a b c e f (I.2+1) :=
      hcut.2.trans_le (hm (Nat.add_le_add_right hfit.2 1))
    by_cases h8 : i ≤ 8
    · rw [if_pos h8]
      exact ⟨hlo.lt_of_ne (fun h => hend h8 q hmem (h ▸ edge_mem a b c e f I.1)), hhi⟩
    · rw [if_neg h8]
      exact ⟨hlo, hhi.le⟩

/-- For the closed switched boxes the literal half-open colour
windows fit the original manuscript regions, including lower endpoints. -/
theorem closed_colour_words_mem_manuscript {M i : ℕ} {a b c e f : ℝ} {l : List ℕ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (hi9 : 9 ≤ i)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hbox : l ∈ secondFunctionalMotherTuples (primeWindow M a f) (manuscriptBox i).length)
    (hword : l.map (secondFunctionalMotherColour b c e) ∈ secondFunctionalMotherGammaWords i) :
    l ∈ manuscriptTuples a b c e f i := by
  apply raw_in_manuscript hi hab hbc hce hef _ (fun h => (by omega : False).elim)
  obtain ⟨hlen, hord, hp⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp hbox
  refine mem_filter.mpr ⟨(secondFunctionalMother_tuple_mem _ _ _).mpr ⟨hlen, hord, ?_⟩, hword⟩
  intro q hq
  obtain ⟨hqP, _, hlo, hhi⟩ := mem_primeWindow.mp (hp q hq)
  exact mem_primeWindow.mpr ⟨hqP, Nat.coprime_one_right _, hlo, hhi⟩

private theorem sifted_prod {l : List ℕ} {z : ℝ}
    (hs : ∀ p ∈ l, p.Prime ∧ z ≤ (p : ℝ)) : Sifted 1 l.prod z := by
  induction l with
  | nil => exact fun q hq _ _ h => hq.ne_one (Nat.dvd_one.mp h)
  | cons q l ih =>
    obtain ⟨hp, hq⟩ := hs q (List.mem_cons_self)
    rw [List.prod_cons, sifted_mul_iff]
    exact ⟨sifted_prime_of_le hp hq, ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))⟩

theorem word_sum_le_manuscriptGamma {N d i : ℕ} {eta a b c e f : ℝ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    ((secondFunctionalMotherGammaWords i).map (literalWord N d a b c e f)).sum ≤
      manuscriptGamma N d a b c e f i + (1 / eta) ^ (manuscriptBox i).length *
        (trimExceptions N d {a,b,c,e,f} ((N : ℝ) ^ eta)).card := by
  rw [raw_words_eq_sum hi]
  let r := (manuscriptBox i).length
  let P := primeWindow 1 a f
  let X := rawTuples a b c e f i
  let Y := manuscriptTuples a b c e f i
  let H : Finset ℝ := {a,b,c,e,f}
  let t := coordinates r
  let E := tupleEmbedding P r
  have hT (l : List ℕ) (hl : l ∈ X) : l ∈ secondFunctionalMotherTuples P r :=
    (mem_filter.mp hl).1
  have hlen (l : List ℕ) (hl : l ∈ X) : l.length = r :=
    ((secondFunctionalMother_tuple_mem P r l).mp (hT l hl)).1
  have hslots (l : List ℕ) (hl : l ∈ X) (q : ℕ) (hq : q ∈ l) :
      q.Prime ∧ (N : ℝ) ^ eta ≤ (q : ℝ) := by
    have hp := ((secondFunctionalMother_tuple_mem P r l).mp (hT l hl)).2.2 q hq
    exact ⟨(mem_primeWindow.mp hp).1, hcut.trans (mem_primeWindow.mp hp).2.2.1⟩
  exact literal_sum_le_clean_sum_add H X Y t List.prod (fun l => l.getD (l.length - 2) 0)
    hN he hd heta
    (by
      intro l hl l' hl' heq
      have h := E.injective (show E ⟨l, hT l hl⟩ = E ⟨l', hT l' hl'⟩ from
        funext fun j => Subtype.ext (congrFun heq j))
      exact congrArg Subtype.val h)
    (by
      intro l hl
      have hr := box_length_ge_two hi
      have hj : l.length - 2 < l.length := by have := hlen l hl; omega
      rw [List.getD_eq_getElem _ _ hj]
      exact (hslots l hl _ (List.getElem_mem hj)).2)
    (fun l hl => sifted_prod (hslots l hl))
    (by
      intro l hl j
      have hj : j.val < l.length := by simpa only [hlen l hl] using j.isLt
      have hm : t l j ∈ l := by
        change l.getD j.val 0 ∈ l
        simpa only [List.getD_eq_getElem _ _ hj] using List.getElem_mem hj
      exact ⟨(hslots l hl _ hm).1, List.dvd_prod hm, (hslots l hl _ hm).2⟩)
    (by
      intro l hl h
      apply raw_in_manuscript hi hab hbc hce hef hl
      intro _ q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have h' := h ⟨j, by simpa only [hlen l hl] using hj⟩
      change (l.getD j 0 : ℝ) ∉ H at h'
      simpa only [List.getD_eq_getElem _ _ hj] using h')

theorem switched_le_manuscript_add {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    P2EnhancedLiteralTwentyOneComparison.literalSwitched N d a b c e f ≤
      manuscriptSwitched N d a b c e f +
        15 * (max 1 (1 / eta)) ^ 6 * (trimExceptions N d {a,b,c,e,f} ((N : ℝ) ^ eta)).card := by
  let H := max 1 (1 / eta)
  let T : ℝ := (trimExceptions N d {a,b,c,e,f} ((N : ℝ) ^ eta)).card
  have hi (i : ℕ) (hi : i ∈ secondFunctionalMotherPrefixIndices) :
      ((secondFunctionalMotherGammaWords i).map (literalWord N d a b c e f)).sum ≤
        manuscriptGamma N d a b c e f i + H ^ 6 * T := by
    have hr : (manuscriptBox i).length ≤ 6 := by
      obtain ⟨hl, hh⟩ := index_bounds hi
      interval_cases i <;> decide
    have hpow : (1 / eta) ^ (manuscriptBox i).length ≤ H ^ 6 :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 (1 / eta)) _).trans
        (pow_le_pow_right₀ (le_max_left 1 (1 / eta)) hr)
    exact (word_sum_le_manuscriptGamma hi hN he hd heta hab hbc hce hef hcut).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)))
  have h := secondFunctionalMother_list_sum_mono secondFunctionalMotherPrefixIndices _ _ hi
  unfold P2EnhancedLiteralTwentyOneComparison.literalSwitched manuscriptSwitched
  rw [List.sum_map_add] at h
  have hlen : secondFunctionalMotherPrefixIndices.length = 15 := by decide
  rw [List.map_const', List.sum_replicate, hlen] at h
  rw [nsmul_eq_mul] at h
  norm_num at h
  change _ ≤ _ + 15 * H ^ 6 * T
  linarith

end
end ImbalancedChen.P2EnhancedTwentyOneManuscriptWords
