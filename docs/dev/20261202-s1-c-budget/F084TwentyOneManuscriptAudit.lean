import ImbalancedChen.P2EnhancedTwentyOneManuscript

open Finset Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedLiteralSieveError
open ImbalancedChen.P2EnhancedTwentyOneTrimError
open ImbalancedChen.P2EnhancedTwentyOneManuscriptWords
open ImbalancedChen.P2EnhancedTwentyOneManuscript
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open scoped Classical

example {N d a : ℕ} {y : ℝ} (hN : 4 ≤ N) (he : Even N) :
    cleanCount N d (d * a) y =
      (((markedQuotients N d).filter (fun n => Squarefree n ∧ d.Coprime n ∧
        a ∣ n ∧ ∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬q ∣ n / a)).card : ℝ) :=
  cleanCount_eq_markedQuotients hN he

example {N d p a : ℕ} {y : ℝ} (hN : 4 ≤ N) (he : Even N)
    (hp : p.Prime) (hlt : p < N) (hd : d * a ∣ N - p)
    (hunit : (N - p) / (d * a) = 1) (hsq : Squarefree a) (hcop : d.Coprime a) :
    p ∈ cleanCarrier N d (d * a) y := by
  have han : a ∣ (N - p) / d := (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right d a).trans hd)).mpr hd
  have hn : (N - p) / d = a := by
    simpa only [Nat.div_div_eq_div_mul, hunit, mul_one] using (Nat.mul_div_cancel' han).symm
  refine mem_filter.mpr ⟨(mem_literalCarrier_iff hN he).mpr ⟨hlt, hp, hd, ?_⟩, ?_⟩
  · intro _ hq _ h
    exact hq.ne_one (Nat.dvd_one.mp (hunit ▸ h))
  · simpa only [hn] using And.intro hsq hcop

example (N d : ℕ) (a c : ℝ) :
    manuscriptPair N d a c a c =
      ∑ q ∈ primeWindow 1 a c, ∑ p ∈ primeWindow 1 a c,
        if p < q ∧ a < (p : ℝ) ∧ a < (q : ℝ) then cleanCount N d (d * p * q) a else 0 :=
  rfl

example : manuscriptBox 7 = [(0,0), (0,0)] ∧ manuscriptBox 8 = [(0,0), (1,1)] ∧
    manuscriptBox 9 = [(1,2), (1,2), (1,2)] ∧ manuscriptBox 10 = [(1,1), (1,1), (2,3)] ∧
    manuscriptBox 11 = [(1,1), (2,2), (2,2)] ∧ manuscriptBox 12 = [(0,0), (0,0), (3,3)] ∧
    manuscriptBox 13 = [(0,0), (1,1), (2,3)] ∧ manuscriptBox 14 = [(0,0), (2,3), (2,3)] ∧
    manuscriptBox 15 = [(1,1), (2,2), (3,3)] ∧
    manuscriptBox 16 = [(2,2), (2,2), (2,2), (2,2)] ∧
    manuscriptBox 17 = [(2,2), (2,2), (2,2), (3,3)] ∧
    manuscriptBox 18 = [(2,2), (2,2), (3,3), (3,3)] ∧
    manuscriptBox 19 = [(1,1), (3,3), (3,3), (3,3)] ∧
    manuscriptBox 20 = [(2,2), (3,3), (3,3), (3,3), (3,3)] ∧
    manuscriptBox 21 = [(3,3), (3,3), (3,3), (3,3), (3,3), (3,3)] := by decide

example (a b c e f : ℝ) :
    manuscriptTuples a b c e f 8 =
      (secondFunctionalMotherTuples (primeWindow 1 a (f+1)) 2).filter
        (fun l : List ℕ => List.Forall₂ (fun (q : ℕ) (I : ℝ × ℝ) =>
          I.1 < (q : ℝ) ∧ (q : ℝ) < I.2) l [(a,b),(b,c)]) := by
  ext l
  simp [manuscriptTuples, manuscriptBox, edge]
  let bounds := fun I : ℕ × ℕ => (edge a b c e f I.1, edge a b c e f (I.2+1))
  have h : [(a,b),(b,c)] = ([(0,0),(1,1)] : List (ℕ × ℕ)).map bounds := rfl
  rw [h, List.forall₂_map_right_iff]
  simp [bounds, edge]

example (N d : ℕ) (a b c e f : ℝ) :
    manuscriptGamma N d a b c e f 21 =
      ∑ l ∈ (secondFunctionalMotherTuples (primeWindow 1 a (f+1)) 6).filter
        (fun l : List ℕ => List.Forall₂ (fun (q : ℕ) (I : ℝ × ℝ) =>
          I.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ I.2) l [(e,f),(e,f),(e,f),(e,f),(e,f),(e,f)]),
          cleanCount N d (d * l.prod) (l.getD (l.length - 2) 0) := by
  unfold manuscriptGamma
  apply sum_congr _ (fun _ _ => rfl)
  ext l
  simp [manuscriptTuples, manuscriptBox, edge]
  let bounds := fun I : ℕ × ℕ => (edge a b c e f I.1, edge a b c e f (I.2+1))
  have h : [(e,f),(e,f),(e,f),(e,f),(e,f),(e,f)] =
      ([(3,3),(3,3),(3,3),(3,3),(3,3),(3,3)] : List (ℕ × ℕ)).map bounds := rfl
  rw [h, List.forall₂_map_right_iff]
  simp [bounds, edge]

example (N d : ℕ) (a b c e f : ℝ) :
    manuscriptLocal N d a b c e f =
      4 * cleanCount N d d a + cleanCount N d d b +
      manuscriptPair N d a c a c + manuscriptPair N d a b c e +
      (secondFunctionalMotherPrefixIndices.map (manuscriptGamma N d a b c e f)).sum -
      (manuscriptSingle N d a f + manuscriptSingle N d a c + manuscriptSingle N d a e) := by
  unfold manuscriptLocal manuscriptSwitched
  ring

example {N d : ℕ} {eta : ℝ} (H : Finset ℝ)
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (heta : 0 < eta)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N) (hz : 2 ≤ (N : ℝ) ^ eta) :
    ((trimExceptions N d H ((N : ℝ) ^ eta)).card : ℝ) ≤
      (1 / eta + Real.log N / Real.log 2 + 2 + H.card) *
        (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta) :=
  trimExceptions_card_le H hN hd hdN heta hlarge hsize hz

example {ι : Type*} {eta epsilon : ℝ} (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (s s0 p1 p2 p3 : ℝ),
      Q ≤ (N : ℝ) → 2 ≤ s → s ≤ p3 → p3 ≤ p2 → p2 ≤ p1 → p1 ≤ s0 →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0) →
      5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) s)) ≤
        (∑ j ∈ E, weight j * manuscriptLocal N (B j)
          (cutoff Q (B j) s0) (cutoff Q (B j) p1) (cutoff Q (B j) p2)
          (cutoff Q (B j) p3) (cutoff Q (B j) s)) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) :=
  twentyOne_manuscript_comparison_on_labels heta hepsilon

example {ι : Type*} {eta epsilon : ℝ} (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ), Q ≤ (N : ℝ) →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) (227/50)) →
      5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) (11/5))) ≤
        (∑ j ∈ E, weight j * manuscriptLocal N (B j)
          (cutoff Q (B j) (227/50)) (cutoff Q (B j) (353/100)) (cutoff Q (B j) (29/10))
          (cutoff Q (B j) (61/25)) (cutoff Q (B j) (11/5))) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) := by
  obtain ⟨T, hT, h⟩ := twentyOne_manuscript_comparison_on_labels (ι := ι) heta hepsilon
  refine ⟨T, hT, fun N hN he Q E B weight hQN => ?_⟩
  exact h N hN he Q E B weight (11/5) (227/50) (353/100) (29/10) (61/25) hQN
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms ImbalancedChen.P2EnhancedTwentyOneTrimError.cleanCount_eq_markedQuotients
#print axioms ImbalancedChen.P2EnhancedTwentyOneTrimError.trim_of_notMem
#print axioms ImbalancedChen.P2EnhancedTwentyOneTrimError.trimExceptions_card_le
#print axioms ImbalancedChen.P2EnhancedTwentyOneTrimError.literal_sum_le_clean_sum_add
#print axioms ImbalancedChen.P2EnhancedTwentyOneManuscriptWords.word_sum_le_manuscriptGamma
#print axioms ImbalancedChen.P2EnhancedTwentyOneManuscriptWords.switched_le_manuscript_add
#print axioms ImbalancedChen.P2EnhancedTwentyOneManuscript.twentyOne_manuscript_comparison_on_labels
