import ImbalancedChen.P5U6ManuscriptCornerMass

/-! Exact positive prime-product sources for the fifteen original switched terms. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedTwentyOneManuscriptWords
open P2EnhancedTwentyOneSameQWeighted (cutoff)

def manuscriptWSeedSwitchTuples (N : ℕ) (t : ℕ × ℕ) (q i : ℕ) : Finset (List ℕ) :=
  let z := cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q)
  manuscriptTuples (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i

def manuscriptWSeedSwitchCofactors (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) : Finset ℕ :=
  manuscriptCleanPositiveCofactors N (t.1 * t.2 * q) l.prod (l.getD (l.length - 2) 0)

private theorem manuscriptSwitchBox_length_ge_two {i : ℕ} (hi : i ∈ secondFunctionalMotherPrefixIndices) :
    2 ≤ (manuscriptBox i).length := by
  have hb : 7 ≤ i ∧ i ≤ 21 := by
    simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  obtain ⟨hlo, hhi⟩ := hb
  interval_cases i <;> decide

/-- The closed manuscript windows retain the ordered prime slots at any
admitted total level. -/
theorem manuscript_switch_tuple_mem {a₀ a₁ a₂ a₃ a₄ : ℝ} {i : ℕ} {l : List ℕ}
    (hl : l ∈ manuscriptTuples a₀ a₁ a₂ a₃ a₄ i) :
    l.length = (manuscriptBox i).length ∧
      l.Pairwise (· < ·) ∧ ∀ p ∈ l, p.Prime ∧ a₀ ≤ (p : ℝ) := by
  have hl' := (Finset.mem_filter.mp hl).1
  obtain ⟨hlen, hsort, hp⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp hl'
  exact ⟨hlen, hsort, fun p hp' => ⟨(mem_primeWindow.mp (hp p hp')).1,
    (mem_primeWindow.mp (hp p hp')).2.2.1⟩⟩

theorem manuscript_switch_cutoff_mem {a₀ a₁ a₂ a₃ a₄ : ℝ} {i : ℕ} {l : List ℕ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (hl : l ∈ manuscriptTuples a₀ a₁ a₂ a₃ a₄ i) :
    l.getD (l.length - 2) 0 ∈ l := by
  have hlen := (manuscript_switch_tuple_mem hl).1
  have hmin := manuscriptSwitchBox_length_ge_two hi
  have hidx : l.length - 2 < l.length := by omega
  exact (List.getD_eq_getElem l 0 hidx).symm ▸ List.getElem_mem hidx

theorem manuscriptWSeed_switch_tuple_mem {N : ℕ} {t : ℕ × ℕ} {q i : ℕ} {l : List ℕ}
    (hl : l ∈ manuscriptWSeedSwitchTuples N t q i) :
    l.length = (manuscriptBox i).length ∧
      l.Pairwise (· < ·) ∧
      ∀ p ∈ l, p.Prime ∧
        cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (227 / 50) ≤ (p : ℝ) := by
  exact manuscript_switch_tuple_mem hl

theorem manuscriptWSeed_switch_cutoff_mem {N : ℕ} {t : ℕ × ℕ} {q i : ℕ} {l : List ℕ}
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (hl : l ∈ manuscriptWSeedSwitchTuples N t q i) :
    l.getD (l.length - 2) 0 ∈ l := by
  exact manuscript_switch_cutoff_mem hi hl

/-- This condition retains the exact unit contribution at every switched
box, including the two final boxes. -/
theorem manuscriptWSeed_switch_unit_mem {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {l : List ℕ}
    (hm : 0 < t.1 * t.2 * q * l.prod) :
    1 ∈ manuscriptWSeedSwitchCofactors N t q l ↔
      t.1 * t.2 * q * l.prod < N ∧ Squarefree l.prod ∧ (t.1 * t.2 * q).Coprime l.prod := by
  unfold manuscriptWSeedSwitchCofactors manuscriptCleanPositiveCofactors
  simp only [Finset.mem_filter, mul_one]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact one_mem_roughNumbers.mpr ((le_div_iff₀ (by exact_mod_cast hm)).mpr
    (by simpa using (Nat.cast_le.mpr h.1.le : (↑(t.1 * t.2 * q * l.prod) : ℝ) ≤ N)))

/-- The actual clean switched atom splits off its prime-complement test
at cofactor one, with the nonunit rough cofactors at the same cutoff. -/
theorem manuscriptWSeed_switch_count_eq_unit_add_nonunit {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    {t : ℕ × ℕ} {q : ℕ} {l : List ℕ} (hb : 0 < t.1 * t.2 * q) (hl : 0 < l.prod) :
    let b := t.1 * t.2 * q
    let m := b * l.prod
    cleanCount N b m (l.getD (l.length - 2) 0) =
      (if m < N ∧ Squarefree l.prod ∧ b.Coprime l.prod ∧ (N - m).Prime then (1 : ℝ) else 0) +
      ∑ r ∈ (manuscriptWSeedSwitchCofactors N t q l).erase 1,
        if (N - m * r).Prime then (1 : ℝ) else 0 := by
  dsimp only
  rw [manuscriptCleanCount_eq_prime_complements hN he hb hl]
  let b := t.1 * t.2 * q
  let m := b * l.prod
  let T := manuscriptWSeedSwitchCofactors N t q l
  let F (r : ℕ) := if (N - m * r).Prime then (1 : ℝ) else 0
  change ((T.filter (fun r => (N - m * r).Prime)).card : ℝ) = _ + ∑ r ∈ T.erase 1, F r
  have hsum : ((T.filter (fun r => (N - m * r).Prime)).card : ℝ) = ∑ r ∈ T, F r := by
    unfold F
    rw [← Finset.sum_filter]
    simp
  rw [hsum]
  have hunit : 1 ∈ T ↔ m < N ∧ Squarefree l.prod ∧ b.Coprime l.prod :=
    manuscriptWSeed_switch_unit_mem (Nat.mul_pos hb hl)
  by_cases hu : 1 ∈ T
  · rw [← Finset.add_sum_erase T F hu]
    have hu' := hunit.mp hu
    change F 1 + ∑ r ∈ T.erase 1, F r =
      (if m < N ∧ Squarefree l.prod ∧ b.Coprime l.prod ∧ (N - m).Prime then 1 else 0) +
        ∑ r ∈ T.erase 1, F r
    have hcond : (m < N ∧ Squarefree l.prod ∧ b.Coprime l.prod ∧ (N - m).Prime) ↔
        (N - m).Prime := ⟨fun hh => hh.2.2.2, fun hh => ⟨hu'.1, hu'.2.1, hu'.2.2, hh⟩⟩
    rw [if_congr hcond rfl rfl]
    simp only [F, mul_one]
  · rw [Finset.erase_eq_of_notMem hu]
    have hu' := mt hunit.mpr hu
    rw [if_neg (fun h => hu' ⟨h.1, h.2.1, h.2.2.1⟩), zero_add]

abbrev ManuscriptWSeedSwitchLabel := Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : List ℕ, ℕ

def manuscriptWSeedSwitchLabels (N : ℕ) (E : ℕ × ℕ → Prop) (i : ℕ) :
    Finset ManuscriptWSeedSwitchLabel :=
  (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
    (manuscriptWSeedSwitchTuples N t q i).sigma (manuscriptWSeedSwitchCofactors N t q)

private def switchWord (j : ManuscriptWSeedSwitchLabel) : List ℕ :=
  j.1.1 :: j.1.2 :: j.2.1 :: (j.2.2.1 ++ j.2.2.2.primeFactorsList)

private theorem switchWord_prod (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) {r : ℕ} (hr : 0 < r) :
    (switchWord ⟨t, q, l, r⟩).prod = t.1 * t.2 * q * l.prod * r := by
  simp only [switchWord, List.prod_cons, List.prod_append, Nat.prod_primeFactorsList hr.ne', mul_assoc]

private theorem switchLabel_admitted {N i : ℕ} (hN : 1 < N)
    (hi : i ∈ secondFunctionalMotherPrefixIndices) {E : ℕ × ℕ → Prop}
    {j : ManuscriptWSeedSwitchLabel} (hj : j ∈ manuscriptWSeedSwitchLabels N E i) :
    (switchWord j).prod < N ∧
      (∀ p ∈ switchWord j, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ)) ∧
      (switchWord j).length ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  obtain ⟨⟨x, y⟩, q, l, r⟩ := j
  obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hq, hrest⟩ := Finset.mem_sigma.mp hrest
  obtain ⟨hl, hr⟩ := Finset.mem_sigma.mp hrest
  obtain ⟨hr', hproduct, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrpos, _, hrough⟩ := mem_roughNumbers.mp hr'
  have hprod : (switchWord ⟨(x, y), q, l, r⟩).prod < N :=
    (switchWord_prod (x, y) q l hrpos).symm ▸ hproduct
  obtain ⟨hb, _, _, hold, hz, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hsel := (manuscriptWSeed_switch_tuple_mem hl).2.2
  have hbase (k : Fin 3) :
      let s := (![x, y, q] : Fin 3 → ℕ) k
      s.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (s : ℝ) := by
    have hprime := (manuscriptWSeed_prefix_prime_coprime hN ht hq k).1
    refine ⟨hprime, hold _ (Nat.mem_primeFactors.mpr ⟨hprime, ?_, hb.ne'⟩)⟩
    fin_cases k
    · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have hslots : ∀ p ∈ switchWord ⟨(x, y), q, l, r⟩,
      p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ) := by
    intro p hp
    simp only [switchWord, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | rfl | rfl | hp | hp
    · exact hbase 0
    · exact hbase 1
    · exact hbase 2
    · exact ⟨(hsel p hp).1, hz.trans (hsel p hp).2⟩
    · have hp' := Nat.prime_of_mem_primeFactorsList hp
      have hz' := hz.trans (hsel _ (manuscriptWSeed_switch_cutoff_mem hi hl)).2
      exact ⟨hp', hz'.trans (hrough p hp' (Nat.dvd_of_mem_primeFactorsList hp))⟩
  refine ⟨hprod, hslots, ?_⟩
  exact P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN) (by norm_num [a]) _
    (fun p hp => (hslots p hp).2) (by exact_mod_cast hprod.le)

private theorem switchWord_injOn (N : ℕ) (E : ℕ × ℕ → Prop) (i : ℕ) :
    Set.InjOn switchWord (manuscriptWSeedSwitchLabels N E i : Set ManuscriptWSeedSwitchLabel) := by
  have hdata (j : ManuscriptWSeedSwitchLabel) (hj : j ∈ manuscriptWSeedSwitchLabels N E i) :
      j.2.2.1.length = (manuscriptBox i).length ∧ 0 < j.2.2.2 := by
    obtain ⟨hl, hr⟩ := Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).2
    exact ⟨(manuscriptWSeed_switch_tuple_mem hl).1, (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1⟩
  intro j hj j' hj' h
  have heq : switchWord j = switchWord j' := h
  simp only [switchWord, List.cons.injEq] at heq
  obtain ⟨h₁, h₂, hq, htail⟩ := heq
  obtain ⟨hl, hr⟩ := hdata j hj
  obtain ⟨hl', hr'⟩ := hdata j' hj'
  obtain ⟨hmarks, hfactor⟩ := List.append_inj htail (hl.trans hl'.symm)
  have hlast := congrArg List.prod hfactor
  rw [Nat.prod_primeFactorsList hr.ne', Nat.prod_primeFactorsList hr'.ne'] at hlast
  exact Sigma.ext (Prod.ext h₁ h₂) (heq_of_eq (Sigma.ext hq (heq_of_eq
    (Sigma.ext hmarks (heq_of_eq hlast)))))

/-- Each occurrence has weight one on its actual ordered marked words.
The occurrence index stays outside the weight, so overlapping original
boxes retain their multiplicity. -/
def manuscriptWSeedSwitchRankWeight (N : ℕ) (E : ℕ × ℕ → Prop) (i k : ℕ)
    (u : Fin k → Fin (N + 1)) : ℝ :=
  if ∃ j ∈ manuscriptWSeedSwitchLabels N E i, switchWord j = List.ofFn (fun v => (u v).val) then 1 else 0

theorem manuscriptWSeed_switch_rank_support {N i : ℕ} (hN : 1 < N)
    (hi : i ∈ secondFunctionalMotherPrefixIndices) {E : ℕ × ℕ → Prop} {k : ℕ}
    {u : Fin k → Fin (N + 1)} (hu : manuscriptWSeedSwitchRankWeight N E i k u ≠ 0) :
    manuscriptWSeedSwitchRankWeight N E i k u = 1 ∧ Part3.labelledProduct u < N ∧
      (∀ j, (u j).val.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (u j).val) ∧
      k ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  unfold manuscriptWSeedSwitchRankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨j, hj, hw⟩ := h
    obtain ⟨hp, hslots, hk⟩ := switchLabel_admitted hN hi hj
    rw [hw, List.prod_ofFn] at hp
    rw [hw, List.length_ofFn] at hk
    exact ⟨rfl, hp, fun v => hslots _ (hw.symm ▸ List.mem_ofFn.mpr ⟨v, rfl⟩), hk⟩
  · exact (hu (if_neg h)).elim

theorem manuscriptWSeed_switch_product_sum {N i : ℕ} (hN : 1 < N)
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedSwitchRankWeight N E i k u * F (Part3.labelledProduct u)) =
    ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ l ∈ manuscriptWSeedSwitchTuples N t q i, ∑ r ∈ manuscriptWSeedSwitchCofactors N t q l,
        F (t.1 * t.2 * q * l.prod * r) := by
  have hrank (k : ℕ) :
      (∑ u ∈ Part3.labelledPrimeTuples k N,
        manuscriptWSeedSwitchRankWeight N E i k u * F (Part3.labelledProduct u)) =
      ∑ j ∈ (manuscriptWSeedSwitchLabels N E i).filter (fun j => (switchWord j).length = k),
        F (switchWord j).prod :=
    manuscript_marked_word_rank_product_sum _ switchWord F
      (fun _ hj => (switchLabel_admitted hN hi hj).1)
      (fun _ hj p hp => ((switchLabel_admitted hN hi hj).2.1 p hp).1)
      (switchWord_injOn N E i)
  simp only [hrank]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (switchLabel_admitted hN hi hj).2.2))]
  simp only [manuscriptWSeedSwitchLabels, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro r hr
  rw [switchWord_prod t q l (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1]

/-- The fixed-rank prime-complement sum equals the genuine clean count
of this switched occurrence, with every original row and seed mark. -/
theorem manuscriptWSeed_gamma_positive_count_eq {N i : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hi : i ∈ secondFunctionalMotherPrefixIndices) (E : ℕ × ℕ → Prop) :
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let z := cutoff (manuscriptPrimeLevel N t) b
      manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i) =
    ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedSwitchRankWeight N E i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
  have hN1 : 1 < N := by omega
  rw [manuscriptWSeed_switch_product_sum hN1 hi E (fun m => if (N - m).Prime then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro q hq
  let b := t.1 * t.2 * q
  have hb : 0 < b := (manuscriptWSeed_comparison_admitted hN1 ht hq).1
  change (∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
    cleanCount N b (b * l.prod) (l.getD (l.length - 2) 0)) = _
  apply Finset.sum_congr rfl
  intro l hl
  have hc : 0 < l.prod := List.prod_pos (fun p hp => ((manuscriptWSeed_switch_tuple_mem hl).2.2 p hp).1.pos)
  rw [manuscriptCleanCount_eq_prime_complements hN he hb hc]
  change (((manuscriptWSeedSwitchCofactors N t q l).filter
    (fun r => (N - b * l.prod * r).Prime)).card : ℝ) = _
  rw [← Finset.sum_filter]
  simp [b]

private theorem secondFunctionalMotherPrefixIndices_nodup :
    secondFunctionalMotherPrefixIndices.Nodup := by decide

/-- The frozen base uses ordinary pair costs for the seventh and eighth
occurrences. Only the tail uses the positive product multiplier. -/
theorem manuscriptWSeed_switched_frozen_split (N d : ℕ) (a b c e f : ℝ) :
    manuscriptSwitched N d a b c e f =
      manuscriptGamma N d a b c e f 7 + manuscriptGamma N d a b c e f 8 +
        ∑ i ∈ Finset.Icc 9 21, manuscriptGamma N d a b c e f i := by
  have hI : secondFunctionalMotherPrefixIndices.toFinset = insert 7 (insert 8 (Finset.Icc 9 21)) := by
    decide
  rw [manuscriptSwitched, ← List.sum_toFinset _ secondFunctionalMotherPrefixIndices_nodup, hI,
    Finset.sum_insert (by decide : 7 ∉ insert 8 (Finset.Icc 9 21)),
    Finset.sum_insert (by decide : 8 ∉ Finset.Icc 9 21), add_assoc]

/-- The positive-cost tail preserves exact occurrence multiplicities,
with the ordinary pair terms 7 and 8 left in the frozen pair budget. -/
theorem manuscriptWSeed_switched_tail_positive_count_eq {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (E : ℕ × ℕ → Prop) :
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let z := cutoff (manuscriptPrimeLevel N t) b
      ∑ i ∈ Finset.Icc 9 21,
        manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i) =
    ∑ i ∈ Finset.Icc 9 21,
      ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
        manuscriptWSeedSwitchRankWeight N E i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
  have hI : Finset.Icc 9 21 ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  simp_rw [Finset.sum_comm (t := Finset.Icc 9 21)]
  apply Finset.sum_congr rfl
  intro i hi
  exact manuscriptWSeed_gamma_positive_count_eq hN he (List.mem_toFinset.mp (hI hi)) E

end

end ImbalancedChen.P5U6CausalLevelGeometry
