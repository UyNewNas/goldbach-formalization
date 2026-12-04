import ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs
import ImbalancedChen.P2MarkedSourceRankCore
import ImbalancedChen.BoundaryArbitraryLog
import ImbalancedChen.P2EnhancedTwentyOneManuscriptWords
import ImbalancedChen.P5U6ManuscriptSwitchedPositive
import ImbalancedChen.P5U6ManuscriptSwitchedMass

/-! The actual Γ9–Γ21 quotient counts on a common-level four-prefix cell. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Finset Filter U11Integral Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P2EnhancedTwentyOneManuscriptWords (manuscriptBox manuscriptTuples closed_colour_words_mem_manuscript)
open P2EnhancedTwentyOneQuotientFinite (quotientPrefixTerm)
open P2EnhancedPrefixMaskDefect (quotientCarrier)
open P5U6CausalLevelGeometry (a prime_prefix_count_le manuscript_marked_word_rank_product_sum
  eventually_marked_products_le_compact_upper eventually_seed_nonunit_rough_bound)
open P5OriginalCoefficientArithmetic (K0)
open P2SeedOmegaLiteralFibre (omegaCap ordinaryTriangle ordinaryRectangle a1 a2)
open P2SeedOmegaLiteralFunctional (badMassLog)
open P5U6CausalLevelGeometry (manuscriptWSeedOrdinaryPairIntegral)

/-- Each original occurrence keeps its own exact half-open colour words. -/
def seedSwitchTuples (N : ℕ) (Q : ℝ) (b i : ℕ) : Finset (List ℕ) :=
  let z := cutoff Q b
  let colour := secondFunctionalMotherColour (z (353 / 100)) (z (29 / 10)) (z (61 / 25))
  (secondFunctionalMotherTuples (primeWindow N (z (227 / 50)) (z (11 / 5))) (manuscriptBox i).length).filter
    (fun l => l.map colour ∈ secondFunctionalMotherGammaWords i)

/-- The half-open actual tuples lie in the original closed switched boxes. -/
theorem seedSwitchTuples_mem_manuscript {N b i : ℕ} {Q : ℝ} {l : List ℕ}
    (hU : 1 ≤ Q / (b : ℝ)) (hi : i ∈ Finset.Icc 9 21) (hl : l ∈ seedSwitchTuples N Q b i) :
    let z := cutoff Q b
    l ∈ manuscriptTuples (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i := by
  intro z
  have hmono {s r : ℝ} (hs : 0 < s) (h : s ≤ r) : z r ≤ z s :=
    Real.rpow_le_rpow_of_exponent_le hU (one_div_le_one_div_of_le hs h)
  have hi' : i ∈ secondFunctionalMotherPrefixIndices := by
    have h := Finset.mem_Icc.mp hi
    simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨ht, hw⟩ := Finset.mem_filter.mp hl
  exact closed_colour_words_mem_manuscript hi' (Finset.mem_Icc.mp hi).1
    (hmono (by norm_num) (by norm_num)) (hmono (by norm_num) (by norm_num))
    (hmono (by norm_num) (by norm_num)) (hmono (by norm_num) (by norm_num)) ht hw

private theorem switch_word_metadata {i : ℕ} (hi : i ∈ Finset.Icc 9 21) :
    (secondFunctionalMotherGammaWords i).Nodup ∧
      (∀ w ∈ secondFunctionalMotherGammaWords i, w.length = (manuscriptBox i).length) ∧
      2 ≤ (manuscriptBox i).length ∧ (manuscriptBox i).length ≤ 6 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i <;> decide

private theorem switchTuple_data {N b i : ℕ} {Q : ℝ} {l : List ℕ}
    (hl : l ∈ seedSwitchTuples N Q b i) :
    l.length = (manuscriptBox i).length ∧ l.Pairwise (· < ·) ∧
      ∀ p ∈ l, p.Prime ∧ p.Coprime N ∧ cutoff Q b (227 / 50) ≤ (p : ℝ) ∧
        (p : ℝ) < cutoff Q b (11 / 5) := by
  obtain ⟨hlen, hord, hw⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp (Finset.mem_filter.mp hl).1
  exact ⟨hlen, hord, fun p hp => mem_primeWindow.mp (hw p hp)⟩

private theorem switchCutoff_mem {N b i : ℕ} {Q : ℝ} {l : List ℕ}
    (hi : i ∈ Finset.Icc 9 21) (hl : l ∈ seedSwitchTuples N Q b i) :
    l.getD (l.length - 2) 0 ∈ l := by
  have hlen := (switchTuple_data hl).1
  have h := (switch_word_metadata hi).2.2.1
  have hindex : l.length - 2 < l.length := by omega
  exact (List.getD_eq_getElem l 0 hindex).symm ▸ List.getElem_mem hindex

private theorem switched_words_eq_sum (N b i : ℕ) (Q : ℝ) (hi : i ∈ Finset.Icc 9 21) :
    let z := cutoff Q b
    ((secondFunctionalMotherGammaWords i).map
      (quotientPrefixTerm N b N (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25))
        (z (11 / 5)))).sum =
      ∑ l ∈ seedSwitchTuples N Q b i, ((quotientCarrier N b l).card : ℝ) := by
  intro z
  let W := secondFunctionalMotherGammaWords i
  let P := secondFunctionalMotherTuples (primeWindow N (z (227 / 50)) (z (11 / 5))) (manuscriptBox i).length
  let C := secondFunctionalMotherColour (z (353 / 100)) (z (29 / 10)) (z (61 / 25))
  obtain ⟨huniq, hlen, _, _⟩ := switch_word_metadata hi
  rw [← List.sum_toFinset _ huniq]
  have hsum : (∑ w ∈ W.toFinset, quotientPrefixTerm N b N (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
        (z (61 / 25)) (z (11 / 5)) w) =
      ∑ w ∈ W.toFinset, ∑ l ∈ P, if l.map C = w then ((quotientCarrier N b l).card : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro w hw
    unfold quotientPrefixTerm
    rw [hlen w (List.mem_toFinset.mp hw)]
  change (∑ w ∈ W.toFinset, _) = _
  rw [hsum, Finset.sum_comm]
  unfold seedSwitchTuples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.sum_ite_eq, List.mem_toFinset, W, C, z]

/-- The thirteen quotient occurrences remain distinct when their colour
words overlap. -/
theorem gammaNineTwentyOne_eq_quotient_sum (N : ℕ) (Q : ℝ) (D : Finset ℕ) :
    gammaNineTwentyOne N Q D =
      ∑ b ∈ D, ∑ i ∈ Finset.Icc 9 21, ∑ l ∈ seedSwitchTuples N Q b i,
        ((quotientCarrier N b l).card : ℝ) := by
  have hlist : (secondFunctionalMotherPrefixIndices.drop 2).Nodup := by decide
  have heq : (secondFunctionalMotherPrefixIndices.drop 2).toFinset = Finset.Icc 9 21 := by decide
  unfold gammaNineTwentyOne
  apply Finset.sum_congr rfl
  intro b _
  rw [← List.sum_toFinset _ hlist, heq]
  exact Finset.sum_congr rfl (fun i hi => switched_words_eq_sum N b i Q hi)

/-- The complete rough cofactor, at the actual next-to-last-prime cutoff. -/
def seedSwitchCofactors (N b : ℕ) (l : List ℕ) : Finset ℕ :=
  let m := b * l.prod
  (roughNumbers ((N : ℝ) / (m : ℝ)) (l.getD (l.length - 2) 0)).filter (fun r => m * r < N)

/-- The cofactor one is present at exactly the original product boundary. -/
theorem seedSwitch_unit_mem {N b : ℕ} {l : List ℕ} (hm : 0 < b * l.prod) :
    1 ∈ seedSwitchCofactors N b l ↔ b * l.prod < N := by
  unfold seedSwitchCofactors
  simp only [Finset.mem_filter, mul_one]
  exact ⟨fun h => h.2, fun h =>
    ⟨one_mem_roughNumbers.mpr ((le_div_iff₀ (by exact_mod_cast hm)).mpr
      (by simpa using (Nat.cast_le.mpr h.le : ((b * l.prod : ℕ) : ℝ) ≤ N))), h⟩⟩

theorem seedSwitch_sum_split_unit {N b : ℕ} {l : List ℕ} (hm : 0 < b * l.prod) (F : ℕ → ℝ) :
    (∑ r ∈ seedSwitchCofactors N b l, F (b * l.prod * r)) =
      (if b * l.prod < N then F (b * l.prod) else 0) +
        ∑ r ∈ (seedSwitchCofactors N b l).erase 1, F (b * l.prod * r) := by
  by_cases h : b * l.prod < N
  · rw [if_pos h, ← Finset.add_sum_erase _ (fun r => F (b * l.prod * r)) ((seedSwitch_unit_mem hm).mpr h)]
    simp only [mul_one]
  · rw [if_neg h, zero_add, Finset.erase_eq_of_notMem (mt (seedSwitch_unit_mem hm).mp h)]

/-- Outside the target-divisor outputs, the exact quotient is equivalent
to a prime complement on the actual rough cofactor carrier. -/
theorem seedSwitch_good_image {N b : ℕ} {l : List ℕ} (hN : 4 ≤ N) (he : Even N)
    (hm : 0 < b * l.prod) (hb : ∀ p : ℕ, p.Prime → p ∣ b → (l.getD (l.length - 2) 0 : ℝ) ≤ p) :
    let m := b * l.prod
    let C := (quotientCarrier N b l).filter (fun P => P.Coprime N)
    let f (P : ℕ) := (N - P) / m
    Set.InjOn f (C : Set ℕ) ∧
      C.image f = (seedSwitchCofactors N b l).filter
        (fun r => (N - m * r).Prime ∧ (N - m * r).Coprime N) := by
  intro m C f
  let z := (l.getD (l.length - 2) 0 : ℝ)
  have hnprime := chen_not_prime_of_even_four_le he hN
  have hdata {P : ℕ} (hP : P ∈ C) :
      P < N ∧ P.Prime ∧ m ∣ N - P ∧ Sifted (b * N) (f P) z ∧ P.Coprime N := by
    obtain ⟨hP, hpc⟩ := Finset.mem_filter.mp hP
    obtain ⟨hR, hp, hd, hs⟩ := Finset.mem_filter.mp hP
    have hh := Finset.mem_range.mp hR
    have hne : P ≠ N := fun h => hnprime (h ▸ hp)
    exact ⟨by omega, hp, hd, hs, hpc⟩
  refine ⟨?_, ?_⟩
  · intro P hP P' hP' hh
    obtain ⟨hP, _, hd, _⟩ := hdata hP
    obtain ⟨hP', _, hd', _⟩ := hdata hP'
    have h := congrArg (m * ·) hh
    change m * ((N - P) / m) = m * ((N - P') / m) at h
    rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at h
    omega
  · ext r
    constructor
    · rintro hr
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hP, hp, hd, hs, hc⟩ := hdata hP
      have hmul : m * f P = N - P := Nat.mul_div_cancel' hd
      have hf : 0 < f P := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hmul; omega)
      have hprod : m * f P < N := hmul.symm ▸ Nat.sub_lt (by omega) hp.pos
      have hX : (f P : ℝ) ≤ N / (m : ℝ) := by
        apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
        rw [mul_comm, ← Nat.cast_mul]
        exact_mod_cast hprod.le
      have hrough : Rough z (f P) := by
        apply rough_iff_no_small_prime.mpr
        intro s hsp hsz hsd
        have hsn : s ∣ N - P := hsd.trans (Nat.div_dvd_of_dvd hd)
        have hsb := hsp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hsz) (hb s hsp h))
        have hsN := hsp.coprime_iff_not_dvd.mpr (fun h => (hp.coprime_iff_not_dvd.mp hc) (by
          have hspP : s ∣ P := by
            have hh := Nat.dvd_sub h hsn
            rwa [show N - (N - P) = P by omega] at hh
          simpa only [(Nat.prime_dvd_prime_iff_eq hsp hp).mp hspP] using h))
        exact hs s hsp (hsb.mul_right hsN) hsz hsd
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_roughNumbers.mpr ⟨hf, hX, hrough⟩, hprod⟩, ?_⟩
      rw [hmul, show N - (N - P) = P by omega]
      exact ⟨hp, hc⟩
    · intro hr
      obtain ⟨hr, hp, hpc⟩ := Finset.mem_filter.mp hr
      obtain ⟨hR, hlt⟩ := Finset.mem_filter.mp hr
      have hrough := (mem_roughNumbers.mp hR).2.2
      change m * r < N at hlt
      let P := N - m * r
      have hsub : N - P = m * r := by dsimp [P]; omega
      have hdiv : m ∣ N - P := hsub.symm ▸ dvd_mul_right m r
      have hf : f P = r := by unfold f; rw [hsub, Nat.mul_div_cancel_left _ hm]
      refine Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp [P]; omega), hp, hdiv, ?_⟩, hpc⟩, hf⟩
      change Sifted (b * N) (f P) z
      rw [hf]
      exact fun s hprime _ hlt => rough_iff_no_small_prime.mp hrough s hprime hlt

private abbrev SwitchPrefix := Σ _ : Four, List ℕ

private def switchPrefixes (N : ℕ) (Q : ℝ) (S : Finset Four) (i : ℕ) : Finset SwitchPrefix :=
  S.sigma fun t => seedSwitchTuples N Q (fullPrefix t) i

private def switchPrefixWord (j : SwitchPrefix) : List ℕ :=
  List.ofFn (slots j.1) ++ j.2

private theorem switchPrefixWord_prod (j : SwitchPrefix) :
    (switchPrefixWord j).prod = fullPrefix j.1 * j.2.prod := by
  simp only [switchPrefixWord, List.prod_append, List.prod_ofFn, fullPrefix]

private theorem switchPrefixWord_length {N i : ℕ} {Q : ℝ} {S : Finset Four} {j : SwitchPrefix}
    (hj : j ∈ switchPrefixes N Q S i) :
    (switchPrefixWord j).length = 4 + (manuscriptBox i).length := by
  simp only [switchPrefixWord, List.length_append, List.length_ofFn,
    (switchTuple_data (Finset.mem_sigma.mp hj).2).1]

private theorem switchPrefixWord_injective : Function.Injective switchPrefixWord := by
  intro j j' h
  obtain ⟨ht, hl⟩ := List.append_inj h (by simp only [List.length_ofFn])
  exact Sigma.ext (U1011OriginalSixteenNativeHarmonic.slots_injective (List.ofFn_injective ht))
    (heq_of_eq hl)

private theorem switchPrefix_prime_floor {N i : ℕ} {Q : ℝ} {S : Finset Four} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {j : SwitchPrefix} (hj : j ∈ switchPrefixes N Q S i) :
    ∀ p ∈ switchPrefixWord j, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ) := by
  obtain ⟨ht, hl⟩ := Finset.mem_sigma.mp hj
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨slots_prime (hS ht) k, ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num [a])).trans (joint_slot_floor hN (hS ht) k)
  · obtain ⟨hprime, _, hlow, _⟩ := (switchTuple_data hl).2.2 p hp
    exact ⟨hprime, (pairCutoff_floor hN (hU _ ht)).trans hlow⟩

private abbrev SwitchLabel := Σ _ : SwitchPrefix, ℕ

private def switchLabels (N : ℕ) (Q : ℝ) (S : Finset Four) (i : ℕ) : Finset SwitchLabel :=
  (switchPrefixes N Q S i).sigma fun j => seedSwitchCofactors N (fullPrefix j.1) j.2

private def switchWord (j : SwitchLabel) : List ℕ :=
  switchPrefixWord j.1 ++ j.2.primeFactorsList

private theorem switchWord_prod (j : SwitchLabel) (hr : 0 < j.2) :
    (switchWord j).prod = fullPrefix j.1.1 * j.1.2.prod * j.2 := by
  rw [switchWord, List.prod_append, switchPrefixWord_prod, Nat.prod_primeFactorsList hr.ne']

private theorem switchWord_injOn (N : ℕ) (Q : ℝ) (S : Finset Four) (i : ℕ) :
    Set.InjOn switchWord (switchLabels N Q S i : Set SwitchLabel) := by
  intro j hj j' hj' h
  obtain ⟨hj, hr⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hj', hr'⟩ := Finset.mem_sigma.mp hj'
  obtain ⟨hprefix, htail⟩ := List.append_inj h (by rw [switchPrefixWord_length hj, switchPrefixWord_length hj'])
  have hr0 := (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1
  have hr0' := (mem_roughNumbers.mp (Finset.mem_filter.mp hr').1).1
  have hlast := congrArg List.prod htail
  rw [Nat.prod_primeFactorsList hr0.ne', Nat.prod_primeFactorsList hr0'.ne'] at hlast
  exact Sigma.ext (switchPrefixWord_injective hprefix) (heq_of_eq hlast)

private theorem switchLabel_admitted {N i : ℕ} {Q : ℝ} {S : Finset Four} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (hi : i ∈ Finset.Icc 9 21) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {j : SwitchLabel} (hj : j ∈ switchLabels N Q S i) :
    (switchWord j).prod < N ∧
      (∀ p ∈ switchWord j, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ)) ∧
      (switchWord j).length < 55 := by
  obtain ⟨hprefix, hr⟩ := Finset.mem_sigma.mp hj
  obtain ⟨ht, hl⟩ := Finset.mem_sigma.mp hprefix
  obtain ⟨hR, hlt⟩ := Finset.mem_filter.mp hr
  obtain ⟨hpos, _, hrough⟩ := mem_roughNumbers.mp hR
  have hprod : (switchWord j).prod < N := (switchWord_prod j hpos).symm ▸ hlt
  have hf : ∀ p ∈ switchWord j, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact switchPrefix_prime_floor hN hS hU hprefix p hp
    · have hprime := Nat.prime_of_mem_primeFactorsList hp
      have hz := ((switchTuple_data hl).2.2 _ (switchCutoff_mem hi hl)).2.2.1
      exact ⟨hprime, ((pairCutoff_floor hN (hU _ ht)).trans hz).trans
        (hrough p hprime (Nat.dvd_of_mem_primeFactorsList hp))⟩
  have hlen := P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN)
    (by norm_num [a] : 0 < a / (227 / 50)) (switchWord j) (fun p hp => (hf p hp).2)
    (by exact_mod_cast hprod.le)
  have hcap : ⌊(a / (227 / 50))⁻¹⌋₊ < 55 := (Nat.floor_lt (by norm_num [a])).mpr (by norm_num [a])
  exact ⟨hprod, hf, hlen.trans_lt hcap⟩

/-- The rank weight preserves both the initial four labels and the
original occurrence index. -/
def seedSwitchRankWeight (N : ℕ) (Q : ℝ) (S : Finset Four) (i k : ℕ) (u : Fin k → Fin (N + 1)) : ℝ :=
  if ∃ j ∈ switchLabels N Q S i, switchWord j = List.ofFn (fun v => (u v).val) then 1 else 0

theorem seedSwitchRankWeight_support {N i : ℕ} {Q : ℝ} {S : Finset Four} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (hi : i ∈ Finset.Icc 9 21) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {k : ℕ} {u : Fin k → Fin (N + 1)} (hu : seedSwitchRankWeight N Q S i k u ≠ 0) :
    seedSwitchRankWeight N Q S i k u = 1 ∧ Part3.labelledProduct u < N ∧
      (∀ v, (u v).val.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ ((u v).val : ℝ)) ∧ k < 55 := by
  unfold seedSwitchRankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨j, hj, hword⟩ := h
    obtain ⟨hp, hf, hk⟩ := switchLabel_admitted hN hi hS hU hj
    rw [hword, List.prod_ofFn] at hp
    rw [hword, List.length_ofFn] at hk
    exact ⟨rfl, hp, fun i => hf _ (hword.symm ▸ List.mem_ofFn.mpr ⟨i, rfl⟩), hk⟩
  · exact (hu (if_neg h)).elim

/-- The rank weights preserve each test of the full physical product. -/
theorem seedSwitch_rank_product_sum {N i : ℕ} {Q : ℝ} {S : Finset Four} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (hi : i ∈ Finset.Icc 9 21) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
      seedSwitchRankWeight N Q S i k u * F (Part3.labelledProduct u)) =
      ∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
        ∑ r ∈ seedSwitchCofactors N (fullPrefix t) l, F (fullPrefix t * l.prod * r) := by
  have hrank (k : ℕ) :
      (∑ u ∈ Part3.labelledPrimeTuples k N, seedSwitchRankWeight N Q S i k u * F (Part3.labelledProduct u)) =
        ∑ j ∈ (switchLabels N Q S i).filter (fun j => (switchWord j).length = k), F (switchWord j).prod :=
    manuscript_marked_word_rank_product_sum _ switchWord F
      (fun _ hj => (switchLabel_admitted hN hi hS hU hj).1)
      (fun _ hj p hp => ((switchLabel_admitted hN hi hS hU hj).2.1 p hp).1)
      (switchWord_injOn N Q S i)
  simp only [hrank]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_range.mpr (switchLabel_admitted hN hi hS hU hj).2.2)]
  simp only [switchLabels, switchPrefixes, Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun r hr =>
    congrArg F (switchWord_prod _ (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1))))

private def switchMultiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 10

private theorem switch_prefix_fibre_card_le {N i m : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (hi : i ∈ Finset.Icc 9 21)
    (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t) :
    ((switchPrefixes N Q S i).filter (fun j => (fullPrefix j.1 * j.2.prod) ∣ m)).card ≤
      switchMultiplicity := by
  let J := (switchPrefixes N Q S i).filter (fun j => (fullPrefix j.1 * j.2.prod) ∣ m)
  let k := 4 + (manuscriptBox i).length
  let slot (j : SwitchPrefix) (r : Fin k) := (switchPrefixWord j).getD r.val 1
  let prod (j : SwitchPrefix) := ∏ r, slot j r
  have hword (j : SwitchPrefix) (hj : j ∈ J) : List.ofFn (slot j) = switchPrefixWord j := by
    have hlen : (switchPrefixWord j).length = k := switchPrefixWord_length (Finset.mem_filter.mp hj).1
    rw [← List.ofFn_get (switchPrefixWord j), List.ofFn_congr hlen]
    congr 1
    funext r
    have hr : r.val < (switchPrefixWord j).length := by simpa only [hlen] using r.isLt
    exact List.getD_eq_getElem _ _ hr
  have hbound := prime_prefix_count_le hN hm hmN (by norm_num [a] : 0 < a / (227 / 50))
    J prod (fun _ => 0) slot (fun _ => rfl)
    (by
      intro j j' hj hj' _ hs
      exact switchPrefixWord_injective ((hword j hj).symm.trans ((congrArg List.ofFn hs).trans (hword j' hj'))))
    (fun j hj r => switchPrefix_prime_floor hN hS hU (Finset.mem_filter.mp hj).1 _
      ((hword j hj) ▸ List.mem_ofFn.mpr ⟨r, rfl⟩))
    (by
      intro j hj
      have h := congrArg List.prod (hword j hj)
      rw [List.prod_ofFn, switchPrefixWord_prod] at h
      change prod j = _ at h
      rw [h]
      exact (Finset.mem_filter.mp hj).2)
  have hk : k ≤ 10 := Nat.add_le_add_left (switch_word_metadata hi).2.2.2 4
  have hbase : 1 ≤ ⌊1 / (a / (227 / 50))⌋₊ := by norm_num [a]
  exact hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase hk))

/-- A target-divisor output costs only a fixed number of marked
prefixes per original occurrence, even where colour words overlap. -/
theorem gammaNineTwentyOne_le_product_add_centre {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 4 ≤ N) (he : Even N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    (hwall : ∀ t ∈ S, cutoff Q (fullPrefix t) (11 / 5) ≤ (t.1.1 : ℝ)) :
    gammaNineTwentyOne N Q (S.image fullPrefix) ≤
      (∑ i ∈ Finset.Icc 9 21, ∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
        seedSwitchRankWeight N Q S i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0)) +
        (13 * switchMultiplicity : ℕ) * (N.primeFactors.card : ℝ) := by
  have hN1 : 1 < N := by omega
  have hnprime := chen_not_prime_of_even_four_le he hN
  have hinj := prefix_injOn_joint.mono hS
  let J := switchPrefixes N Q S
  let C (j : SwitchPrefix) := quotientCarrier N (fullPrefix j.1) j.2
  let m (j : SwitchPrefix) := fullPrefix j.1 * j.2.prod
  let good (j : SwitchPrefix) : ℝ :=
    ((seedSwitchCofactors N (fullPrefix j.1) j.2).filter (fun r => (N - m j * r).Prime)).card
  let bad (j : SwitchPrefix) : ℝ :=
    ∑ P ∈ N.primeFactors, if m j ∣ N - P then (1 : ℝ) else 0
  have hlocal (i : ℕ) (hi : i ∈ Finset.Icc 9 21) (j : SwitchPrefix) (hj : j ∈ J i) :
      ((C j).card : ℝ) ≤ good j + bad j := by
    obtain ⟨ht, hl⟩ := Finset.mem_sigma.mp hj
    have hm : 0 < m j := by
      change 0 < fullPrefix j.1 * j.2.prod
      rw [← switchPrefixWord_prod]
      exact List.prod_pos (fun p hp => (switchPrefix_prime_floor hN1 hS hU hj p hp).1.pos)
    have hb (q : ℕ) (hq : q.Prime) (hd : q ∣ fullPrefix j.1) :
        (j.2.getD (j.2.length - 2) 0 : ℝ) ≤ q := by
      obtain ⟨r, _, hr⟩ := (hq.prime.dvd_finsetProd_iff (slots j.1)).mp hd
      have hmin : j.1.1.1 ≤ slots j.1 r := (slots_strictAnti (hS ht)).antitone (Fin.le_last r)
      rw [(Nat.prime_dvd_prime_iff_eq hq (slots_prime (hS ht) r)).mp hr]
      exact (((switchTuple_data hl).2.2 _ (switchCutoff_mem hi hl)).2.2.2.le.trans
        (hwall j.1 ht)).trans (by exact_mod_cast hmin)
    obtain ⟨hgoodinj, hgoodim⟩ := seedSwitch_good_image hN he hm hb
    have hg : ((C j).filter (fun P => P.Coprime N)).card ≤
        ((seedSwitchCofactors N (fullPrefix j.1) j.2).filter (fun r => (N - m j * r).Prime)).card := by
      rw [← Finset.card_image_of_injOn hgoodinj, hgoodim]
      exact Finset.card_le_card (fun r hr => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩)
    have hbnd : ((C j).filter (fun P => ¬ P.Coprime N)).card ≤
        (N.primeFactors.filter (fun P => m j ∣ N - P)).card := by
      apply Finset.card_le_card
      intro P hP
      obtain ⟨hP, hnot⟩ := Finset.mem_filter.mp hP
      obtain ⟨_, hp, hd, _⟩ := Finset.mem_filter.mp hP
      have hpN : P ∣ N := by by_contra hno; exact hnot (hp.coprime_iff_not_dvd.mpr hno)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hd⟩
    have hsplit := (C j).card_filter_add_card_filter_not (fun P => P.Coprime N)
    have h : (C j).card ≤
        ((seedSwitchCofactors N (fullPrefix j.1) j.2).filter (fun r => (N - m j * r).Prime)).card +
          (N.primeFactors.filter (fun P => m j ∣ N - P)).card := by
      rw [← hsplit]
      exact Nat.add_le_add hg hbnd
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_add, good, bad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  have hbad (i : ℕ) (hi : i ∈ Finset.Icc 9 21) :
      (∑ j ∈ J i, bad j) ≤ (switchMultiplicity : ℝ) * N.primeFactors.card := by
    unfold bad
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _P ∈ N.primeFactors, (switchMultiplicity : ℝ) := by
        apply Finset.sum_le_sum
        intro P hP
        have hp := Nat.mem_primeFactors.mp hP
        have hlt : P < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp.2.1) (fun h => hnprime (h ▸ hp.1))
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast switch_prefix_fibre_card_le hN1 (Nat.sub_pos_of_lt hlt) (Nat.sub_le N P) hi hS hU
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgood (i : ℕ) (hi : i ∈ Finset.Icc 9 21) :
      (∑ j ∈ J i, good j) = ∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
        seedSwitchRankWeight N Q S i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
    rw [seedSwitch_rank_product_sum hN1 hi hS hU (fun m => if (N - m).Prime then (1 : ℝ) else 0)]
    simp only [J, switchPrefixes, good, m, Finset.sum_sigma, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : gammaNineTwentyOne N Q (S.image fullPrefix) =
      ∑ i ∈ Finset.Icc 9 21, ∑ j ∈ J i, ((C j).card : ℝ) := by
    rw [gammaNineTwentyOne_eq_quotient_sum, Finset.sum_image hinj, Finset.sum_comm]
    simp only [J, switchPrefixes, Finset.sum_sigma, C]
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 9 21, ((∑ j ∈ J i, good j) + (switchMultiplicity : ℝ) * N.primeFactors.card) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.sum_le_sum (hlocal i hi)).trans (by rw [Finset.sum_add_distrib]; exact add_le_add_right (hbad i hi) _)
    _ = _ := by
      have hc : (Finset.Icc 9 21 : Finset ℕ).card = 13 := by decide
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc,
        Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
      exact congrArg (· + _) (Finset.sum_congr rfl hgood)

/-- The unsifted mass of the thirteen actual switched occurrences. -/
def gammaNineTwentyOneMass (N : ℕ) (Q : ℝ) (S : Finset Four) : ℝ :=
  ∑ i ∈ Finset.Icc 9 21, ∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
    ((seedSwitchCofactors N (fullPrefix t) l).card : ℝ)

/-- The signed PP sum uses the exact labelled product of every original occurrence. -/
def gammaNineTwentyOneSignedAP (N : ℕ) (Q : ℝ) (S : Finset Four) (M : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 9 21, ∑ k ∈ Finset.range 55,
    Part3.primeProductSignedError k N N M rho (seedSwitchRankWeight N Q S i k)

/-- The Γ9–Γ21 quotient counts consume the actual compact upper
coefficient. Centre, small-output and coprimality costs are paid
in one prescribed tolerance. -/
theorem eventually_cell_gammaNineTwentyOne_le_compact_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      gammaNineTwentyOne N Q (S.image fullPrefix) ≤
        gammaNineTwentyOneMass N Q S * physicalDensitySum (M N) (rho N) +
          gammaNineTwentyOneSignedAP N Q S (M N) (rho N) + epsilon * singularNormalization N := by
  intro B p level policy M rho hshort
  let Q (N : ℕ) := (N : ℝ) ^ level
  let S (N : ℕ) := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
  let W (N i k : ℕ) := seedSwitchRankWeight N (Q N) (S N) i k
  let I := Finset.Icc 9 21
  have hS (N : ℕ) : S N ⊆ P5U1011JointOverlap.jointSelector N E :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hdata (N : ℕ) (hN : 1 < N) (t : Four) (ht : t ∈ S N) :=
    cell_row_bounds hN E heta j ht hprofile hshort
  have hU (N : ℕ) (hN : 1 < N) (t : Four) (ht : t ∈ S N) := (hdata N hN t ht).1
  have hW (N i k : ℕ) (u : Fin k → Fin (N + 1)) : 0 ≤ W N i k u ∧ W N i k u ≤ 1 := by
    unfold W seedSwitchRankWeight
    split_ifs <;> norm_num
  have hupper := eventually_marked_products_le_compact_upper (h := h) (m := m) he hp hreserve I
    (Finset.range 55) W (a / (227 / 50)) (epsilon / 2) (by norm_num [a]) (half_pos hepsilon) hW
    (by
      intro i hi k _ N hN u hu
      have hh := seedSwitchRankWeight_support hN hi (hS N) (hU N hN) hu
      exact ⟨hh.2.1, hh.2.2.1⟩)
  let C : ℝ := (13 * switchMultiplicity : ℕ)
  have hcentre := eventually_powerLog_le_singularNormalization (C / Real.log 2) 0 1
    (by norm_num) (epsilon / 2) (half_pos hepsilon)
  filter_upwards [hupper, hcentre, eventually_ge_atTop (4 : ℕ)] with N huv hc hN
  intro hEven
  dsimp only
  have hN1 : 1 < N := by omega
  have hwall (t : Four) (ht : t ∈ S N) : cutoff (Q N) (fullPrefix t) (11 / 5) ≤ (t.1.1 : ℝ) :=
    (hdata N hN1 t ht).2.2.trans (hdata N hN1 t ht).2.1
  have hs := gammaNineTwentyOne_le_product_add_centre hN hEven (hS N) (hU N hN1) hwall
  have hcn : C * N.primeFactors.card ≤ (epsilon / 2) * singularNormalization N := by
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hz := (le_div_iff₀ hl).mpr (primeFactors_card_mul_log_two_le N (by omega))
    calc
      _ ≤ C * (Real.log (N : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
      _ = (C / Real.log 2) * Real.log (N : ℝ) := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hc
  have hmass : (∑ i ∈ I, ∑ k ∈ Finset.range 55, p5z_labelledMass (Part3.labelledPrimeTuples k N) (W N i k)) =
      gammaNineTwentyOneMass N (Q N) (S N) := by
    unfold gammaNineTwentyOneMass
    apply Finset.sum_congr rfl
    intro i hi
    have hm := seedSwitch_rank_product_sum hN1 hi (hS N) (hU N hN1) (fun _ => 1)
    simpa only [W, mul_one, p5z_labelledMass, Finset.sum_const, nsmul_eq_mul] using hm
  change _ ≤ _ * physicalDensitySum (M N) (rho N) +
    gammaNineTwentyOneSignedAP N (Q N) (S N) (M N) (rho N) + (epsilon / 2) * singularNormalization N at huv
  rw [hmass] at huv
  change gammaNineTwentyOne N (Q N) ((S N).image fullPrefix) ≤
    gammaNineTwentyOneMass N (Q N) (S N) * physicalDensitySum (M N) (rho N) +
      gammaNineTwentyOneSignedAP N (Q N) (S N) (M N) (rho N) + epsilon * singularNormalization N
  change _ ≤ (∑ i ∈ I, ∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
    W N i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0)) + C * N.primeFactors.card at hs
  linarith only [hs, huv, hcn]

/-- The nonunit cofactor mass obeys the existing uniform Buchstab bound,
including the transition at the actual moving cutoff. -/
theorem eventually_seedSwitch_nonunit_mass_le (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : ℝ) (b i : ℕ), 0 < b →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / (b : ℝ) →
      i ∈ Finset.Icc 9 21 → ∀ l ∈ seedSwitchTuples N Q b i,
      let z := (l.getD (l.length - 2) 0 : ℝ)
      let X := (N : ℝ) / ((b * l.prod : ℕ) : ℝ)
      (((seedSwitchCofactors N b l).erase 1).card : ℝ) ≤
        if z ≤ X then (buchstab (Real.log X / Real.log z) + epsilon) * X / Real.log z else 0 := by
  filter_upwards [eventually_seed_nonunit_rough_bound epsilon hepsilon, eventually_ge_atTop 2] with N h hN2
  intro Q b i hb hU hi l hl z X
  have hN : 1 < N := by omega
  have hz := (pairCutoff_floor hN hU).trans ((switchTuple_data hl).2.2 _ (switchCutoff_mem hi hl)).2.2.1
  have hm : 0 < b * l.prod := Nat.mul_pos hb (List.prod_pos (fun p hp => ((switchTuple_data hl).2.2 p hp).1.pos))
  have hX : X ≤ N := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm)
  refine (show (((seedSwitchCofactors N b l).erase 1).card : ℝ) ≤
        (((roughNumbers X z).erase 1).card : ℝ) from ?_).trans (h X z hX hz)
  exact_mod_cast Finset.card_le_card (Finset.erase_subset_erase 1 (Finset.filter_subset _ _))


private theorem switch_unit_product_le {N i : ℕ} {level : ℝ} {E : ℕ × ℕ → Prop} {t : Four}
    (hN : 1 < N) (ht : t ∈ P5U1011JointOverlap.jointSelector N E)
    (hlevel : level < 153 / 256) (hi : i ∈ Finset.Icc 9 21) {l : List ℕ} :
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    1 < Q / (b : ℝ) → cutoff Q b (11 / 5) ≤ (t.1.1 : ℝ) →
    l ∈ seedSwitchTuples N Q b i →
      ((b * l.prod : ℕ) : ℝ) ≤ (N : ℝ) ^ (49 / 50 : ℝ) := by
  intro Q b hU hwall hl
  let U := Q / (b : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hNr
  have hlogN := Real.log_pos hNr
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hN0 _
  have hb : 0 < b := Finset.prod_pos (fun k _ => (slots_prime ht k).pos)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hp₁ : t.1.1.Prime := slots_prime ht 3
  have hp₁0 : (0 : ℝ) < t.1.1 := Nat.cast_pos.mpr hp₁.pos
  have hlogp₁ : 0 ≤ Real.log (t.1.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp₁.one_lt.le)
  have hlogb : 4 * Real.log (t.1.1 : ℝ) ≤ Real.log (b : ℝ) := by
    change _ ≤ Real.log ((∏ k : Fin 4, slots t k : ℕ) : ℝ)
    rw [Nat.cast_prod, Real.log_prod (fun k _ => (Nat.cast_pos.mpr (slots_prime ht k).pos : (0 : ℝ) < _).ne')]
    have hterm (k : Fin 4) : Real.log (t.1.1 : ℝ) ≤ Real.log (slots t k : ℝ) :=
      Real.log_le_log hp₁0 (by exact_mod_cast (slots_strictAnti ht).antitone (Fin.le_last k))
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun k _ => hterm k)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using h
  have hlogUeq : Real.log U = level * Real.log N - Real.log (b : ℝ) := by
    unfold U
    rw [Real.log_div hQ0.ne' hb0.ne']
    exact congrArg (· - Real.log (b : ℝ)) (Real.log_rpow hN0 level)
  have hp (q : ℕ) (hq : q ∈ l) := (switchTuple_data hl).2.2 q hq
  have hlogp (q : ℕ) (hq : q ∈ l) : Real.log (q : ℝ) ≤ (5 / 11 : ℝ) * Real.log U := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (hp q hq).1.pos) (hp q hq).2.2.2.le
    change Real.log (q : ℝ) ≤ Real.log (U ^ (1 / (11 / 5 : ℝ))) at h
    rw [Real.log_rpow hU0] at h
    simpa only [show (1 / (11 / 5 : ℝ)) = 5 / 11 by norm_num] using h
  have hlen : l.length ≤ 6 := (switchTuple_data hl).1.trans_le (switch_word_metadata hi).2.2.2
  have hlogprod (c : ℝ) (hc : 0 ≤ c) (hterm : ∀ q ∈ l, Real.log (q : ℝ) ≤ c) :
      Real.log (l.prod : ℝ) ≤ 6 * c := by
    rw [Nat.cast_list_prod, Real.log_list_prod, List.map_map]
    · calc
        _ ≤ (l.length : ℝ) * c := by
          have h := List.sum_le_card_nsmul (l.map (fun q : ℕ => Real.log (q : ℝ)))
            c (by simpa only [List.forall_mem_map] using hterm)
          simpa only [Function.comp_def, List.length_map, nsmul_eq_mul] using h
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hc
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact (Nat.cast_pos.mpr (hp q hq).1.pos).ne'
  have hprodU := hlogprod ((5 / 11 : ℝ) * Real.log U) (by positivity) hlogp
  have hprodMin := hlogprod (Real.log (t.1.1 : ℝ)) hlogp₁ (fun q hq =>
    Real.log_le_log (Nat.cast_pos.mpr (hp q hq).1.pos) ((hp q hq).2.2.2.le.trans hwall))
  have hl0 : (0 : ℝ) < l.prod := Nat.cast_pos.mpr (List.prod_pos (fun q hq => (hp q hq).1.pos))
  have hcap := mul_le_mul_of_nonneg_right hlevel.le hlogN.le
  rw [Nat.cast_mul, ← Real.log_le_log_iff (mul_pos hb0 hl0) (Real.rpow_pos_of_pos hN0 _),
    Real.log_mul hb0.ne' hl0.ne', Real.log_rpow hN0]
  linarith only [hlogb, hlogUeq, hprodU, hprodMin, hcap, hlogN]

/-- The unit-cofactor mass of all thirteen original occurrences is
negligible on a four-prefix cell admitting the actual short cutoff. -/
theorem eventually_cell_gammaNineTwentyOne_units_le {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      (∑ i ∈ Finset.Icc 9 21, ∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
        if 1 ∈ seedSwitchCofactors N (fullPrefix t) l then (1 : ℝ) else 0) ≤
        epsilon * (N : ℝ) / Real.log N := by
  intro B p level hshort
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop 2, eventually_powerLog_le_logAccuracy
    ((13 * switchMultiplicity : ℕ) : ℝ) (49 / 50) 0 1 (by norm_num) epsilon hepsilon] with N hN2 hpay
  intro Q S
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdata (t : Four) (ht : t ∈ S) := cell_row_bounds hN E heta j ht hprofile hshort
  have hU (t : Four) (ht : t ∈ S) := (hdata t ht).1
  let P := Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 50 : ℝ)⌋₊
  have hP : (P.card : ℝ) ≤ (N : ℝ) ^ (49 / 50 : ℝ) := by
    dsimp only [P]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hPN : ∀ p ∈ P, 0 < p ∧ p ≤ N := by
    intro p hp
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hp
    refine ⟨hpos, ?_⟩
    have hpow : (N : ℝ) ^ (49 / 50 : ℝ) ≤ N := Real.rpow_le_self_of_one_le hNr.le (by norm_num)
    exact_mod_cast ((Nat.cast_le.mpr hle : (p : ℝ) ≤ (⌊(N : ℝ) ^ (49 / 50 : ℝ)⌋₊ : ℕ)).trans
      ((Nat.floor_le (by positivity)).trans hpow))
  let m (j : SwitchPrefix) := fullPrefix j.1 * j.2.prod
  have hbound (i : ℕ) (hi : i ∈ Finset.Icc 9 21) :
      (∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
        if 1 ∈ seedSwitchCofactors N (fullPrefix t) l then (1 : ℝ) else 0) ≤
        (switchMultiplicity : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
    let J := (switchPrefixes N Q S i).filter (fun j => 1 ∈ seedSwitchCofactors N (fullPrefix j.1) j.2)
    have hm (j : SwitchPrefix) (hj : j ∈ J) : m j ∈ P := by
      obtain ⟨ht, hl⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hj).1
      have hU1 := (Real.one_lt_rpow hNr (by norm_num)).trans_le (hU j.1 ht)
      have hpos : 0 < m j := by
        change 0 < fullPrefix j.1 * j.2.prod
        rw [← switchPrefixWord_prod]
        exact List.prod_pos (fun r hr => (switchPrefix_prime_floor hN hS hU (Finset.mem_filter.mp hj).1 r hr).1.pos)
      have hwall := (hdata j.1 ht).2.2.trans (hdata j.1 ht).2.1
      exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor (switch_unit_product_le hN (hS ht) hlevel hi hU1 hwall hl)⟩
    have hcard : J.card ≤ P.card * switchMultiplicity := by
      rw [Finset.card_eq_sum_card_fiberwise hm]
      exact (Finset.sum_le_sum (fun p hp => by
        have hcap := hPN p hp
        refine (Finset.card_le_card (t := (switchPrefixes N Q S i).filter (fun j => m j ∣ p)) ?_).trans
          (switch_prefix_fibre_card_le hN hcap.1 hcap.2 hi hS hU)
        intro j hj
        obtain ⟨hj, hprod⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hprod ▸ dvd_refl _⟩)).trans_eq (by simp)
    calc
      _ = (J.card : ℝ) := by
        have hs : (∑ j ∈ switchPrefixes N Q S i,
            if 1 ∈ seedSwitchCofactors N (fullPrefix j.1) j.2 then (1 : ℝ) else 0) = (J.card : ℝ) := by
          rw [← Finset.sum_filter]
          simp only [J, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [switchPrefixes, Finset.sum_sigma] at hs
        exact hs
      _ ≤ (P.card : ℝ) * (switchMultiplicity : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 9 21, (switchMultiplicity : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) :=
      Finset.sum_le_sum hbound
    _ = ((13 * switchMultiplicity : ℕ) : ℝ) * (N : ℝ) ^ (49 / 50 : ℝ) := by
      have hc : (Finset.Icc 9 21 : Finset ℕ).card = 13 := by decide
      simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    _ ≤ _ := by simpa only [pow_zero, pow_one, mul_one] using hpay


/-- The switched mass entering the Buchstab kernel after paying the
unit cofactors of the same exact source. -/
def gammaNineTwentyOneNonunitMass (N : ℕ) (Q : ℝ) (S : Finset Four) : ℝ :=
  ∑ i ∈ Finset.Icc 9 21, ∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
    (((seedSwitchCofactors N (fullPrefix t) l).erase 1).card : ℝ)

/-- All unit classes are paid before applying the nonunit Buchstab kernel
to the exact switched product mass. -/
theorem eventually_cell_gammaNineTwentyOneMass_le_nonunit {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      (singularSeries N / Real.log N) * gammaNineTwentyOneMass N Q S ≤
        (singularSeries N / Real.log N) * gammaNineTwentyOneNonunitMass N Q S +
        epsilon * singularNormalization N := by
  intro B p level hshort
  filter_upwards [eventually_cell_gammaNineTwentyOne_units_le E heta j hordinary epsilon hepsilon hshort,
    eventually_ge_atTop (2 : ℕ)] with N h hN
  intro Q S
  let units (i : ℕ) : ℝ := ∑ t ∈ S, ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
    if 1 ∈ seedSwitchCofactors N (fullPrefix t) l then (1 : ℝ) else 0
  have hmass : gammaNineTwentyOneMass N Q S =
      gammaNineTwentyOneNonunitMass N Q S + ∑ i ∈ Finset.Icc 9 21, units i := by
    unfold gammaNineTwentyOneMass gammaNineTwentyOneNonunitMass units
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro l _
    let A := seedSwitchCofactors N (fullPrefix t) l
    change (A.card : ℝ) = ((A.erase 1).card : ℝ) + if 1 ∈ A then 1 else 0
    by_cases hu : 1 ∈ A
    · have hc := Finset.card_erase_add_one hu
      rw [if_pos hu]
      exact_mod_cast hc.symm
    · rw [if_neg hu, add_zero, Finset.erase_eq_of_notMem hu]
  rw [hmass, mul_add]
  apply add_le_add_right
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
  change (∑ i ∈ Finset.Icc 9 21, units i) ≤ epsilon * (N : ℝ) / Real.log N at h
  exact (mul_le_mul_of_nonneg_left h
    (div_nonneg (singularSeries_pos N).le hlog.le)).trans_eq (by unfold singularNormalization; ring)

/-- The actual short-seed upper bound with the whole switched tail
expressed on the very source used by its positive PP sum. -/
theorem exists_cell_short_seed_with_all_gamma {n : ℕ} (E : ℕ × ℕ → Prop)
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
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X₁ X₂ X₃ X₄ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ 0 < X₄ ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
            (∑ i : Fin 3, P2EnhancedSingletonBaseIntegral.singletonBase (227 / 50) (singletonArgs i)) +
            2 * epsilon + (1 + epsilon) * ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) +
              ordinaryTriangle a1 + ordinaryRectangle a1 a2 + 2 * epsilon) +
            K0 * omegaCap * (227 / 50) / 4 * badMassLog) * Theta N Q D (fun _ => 1) +
          K0 * ((singularSeries N / Real.log N) * gammaNineTwentyOneNonunitMass N Q S) +
          (gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + gammaFiveSixLongAP N Q D X₃ +
            gammaFiveCornerSignedAP N Q S (M N) (rho N) + gammaSevenEightLongAP N Q D X₄ +
            gammaNineTwentyOneSignedAP N Q S (M N) (rho N)) + reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, X₄, hX₁, hX₂, hX₃, hX₄, hs⟩ :=
    exists_cell_short_seed_with_gammaSevenEight E heta j hordinary (h := h) (m := m) he hp hreserve
      epsilon (reserve / 3) hepsilon (by positivity) hshort hA
  have ht := eventually_cell_gammaNineTwentyOne_le_compact_upper E heta j hordinary
    (h := h) (m := m) he hp hreserve (reserve / 3) (by positivity) hshort
  have hK : 0 < K0 := by norm_num [K0]
  have hmass := eventually_cell_gammaNineTwentyOneMass_le_nonunit E heta j hordinary
    (reserve / (3 * K0)) (by positivity) hshort
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, X₄, hX₁, hX₂, hX₃, hX₄, ?_⟩
  filter_upwards [hs, ht, hA, hmass] with N hs ht hA hmass
  intro hEven Q S D
  have hpos : 0 ≤ gammaNineTwentyOneMass N Q S :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  have hmul : gammaNineTwentyOneMass N Q S * physicalDensitySum (M N) (rho N) ≤
      K0 * ((singularSeries N / Real.log N) * gammaNineTwentyOneMass N Q S) :=
    (mul_le_mul_of_nonneg_left (hA hEven) hpos).trans_eq (by ring)
  have hs' := hs hEven
  have ht' := ht hEven
  have hunit := mul_le_mul_of_nonneg_left hmass hK.le
  have hscale : K0 * (reserve / (3 * K0)) = reserve / 3 := by
    field_simp [hK.ne']
  have hscaled : K0 * (reserve / (3 * K0) * singularNormalization N) =
      reserve / 3 * singularNormalization N := by rw [← mul_assoc, hscale]
  rw [mul_add, hscaled] at hunit
  dsimp only at hs' ht' hmul hunit ⊢
  linarith only [hs', ht', hmul, hunit]

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
