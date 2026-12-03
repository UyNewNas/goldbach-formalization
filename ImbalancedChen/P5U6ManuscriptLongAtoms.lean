import ImbalancedChen.P5U6ManuscriptAtomConvolution

/-! Reindex the original signed long sum by full marked words and their
fine labels, retaining the genuine signed contribution of removed rows
and of cells without a stable representative. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open scoped Classical BigOperators List
open P2PhysicalIncomingPrefixCells (CapPlan)
open P2ActualPairPlanRawSupport (PlanCeiling)
open P2OriginalPairRootRoughProducer (pairPolicy)
open P2LowerCanonicalRetainedTrace (actual_chosen_eq_canonical)
open P5CausalPrimeCorrectionPayment (cutoff)
open P5SelectedMaskTransport (sixthSupport)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

abbrev ManuscriptLongIndex := (_t : ℕ × ℕ) × ℕ

def manuscriptLongIndices (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) : Finset ManuscriptLongIndex :=
  (manuscriptRows N E).sigma fun t =>
    fixedEvenRoughSupport (policy t) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N)

def manuscriptLongWord (i : ManuscriptLongIndex) : List ℕ :=
  i.1.2 :: i.1.1 :: i.2.primeFactorsList.reverse

def manuscriptFineIndex (N : ℕ) (tau : ℝ) (p : ℕ) : ℕ :=
  ⌊(Real.log (p : ℝ) / Real.log N) / tau⌋₊

def manuscriptLongLabels (N : ℕ) (tau : ℝ) (i : ManuscriptLongIndex) : List ℕ :=
  (manuscriptLongWord i).map (manuscriptFineIndex N tau)

def manuscriptLongWeight (B : ℝ) (N : ℕ) (precision : ℝ)
    (policy : (ℕ × ℕ) → List ℕ → Bool) (i : ManuscriptLongIndex) : ℝ :=
  let c := fixedEvenRoughCoefficient (policy i.1) N (Nat.ceil (cutoff N))
    (manuscriptBetaCutoff N precision) (cutoff N) i.2
  c * ∑ s ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
    manuscriptAtomBeta N precision c s *
      (if panModulusCutoff N B < s * (manuscriptLongWord i).prod then
        finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N
          (s * (manuscriptLongWord i).prod) else 0)

private theorem long_rough_word {N : ℕ} {precision : ℝ} {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    i.2.primeFactorsList.reverse <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) := by
  have hr := (Finset.mem_sigma.mp hi).2
  unfold fixedEvenRoughSupport at hr
  obtain ⟨leaf, hleaf, hp⟩ := (mem_firstExitRetainedModuli _ _ _).mp hr
  have hsub := mem_firstExitRootLeaves_selected_reverse_sublist _ (fun _ => 1) _ leaf hleaf
  have hprod := (List.prod_reverse leaf.selected).trans hp
  rw [← actual_chosen_eq_canonical _ _ _ _ _ hsub hprod]
  exact hsub

private theorem long_word_sorted {N : ℕ} {precision : ℝ} {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    (manuscriptLongWord i).SortedGT := by
  have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).1).1
  have gates := (Finset.mem_filter.mp ht).2
  have hmark : i.1.1 < i.1.2 := by exact_mod_cast gates.2.1.trans_le gates.2.2.1
  apply List.Pairwise.sortedGT
  have hs := long_rough_word hi
  have hp : ∀ q ∈ i.2.primeFactorsList.reverse, q < i.1.1 := by
    intro q hq
    exact_mod_cast (mem_roughPrimeUniverse_upper (hs.subset hq)).trans_le gates.1
  exact List.pairwise_cons.mpr ⟨fun q hq => (List.mem_cons.mp hq).elim
    (fun h => h ▸ hmark) (fun h => (hp q h).trans hmark),
    List.pairwise_cons.mpr ⟨hp, (roughPrimeUniverse_pairwise_gt _ _ _ _).sublist hs⟩⟩

private theorem long_word_prod {N : ℕ} {precision : ℝ} {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    (manuscriptLongWord i).prod = i.1.1 * i.1.2 * i.2 := by
  have hs := fixedEvenRoughSupport_squarefree _ _ _ _ _ (Finset.mem_sigma.mp hi).2
  simp only [manuscriptLongWord, List.prod_cons, List.prod_reverse, Nat.prod_primeFactorsList hs.ne_zero]
  ac_rfl

theorem manuscriptLongPrimeSum_eq_word_sum (B : ℝ) (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    manuscriptLongPrimeSum B N precision E policy =
      ∑ i ∈ manuscriptLongIndices N precision E policy, manuscriptLongWeight B N precision policy i := by
  rw [manuscriptLongPrimeSum_eq_common_beta, manuscriptLongIndices, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro d hd
  have hi : (⟨t, d⟩ : ManuscriptLongIndex) ∈ manuscriptLongIndices N precision E policy :=
    Finset.mem_sigma.mpr ⟨ht, hd⟩
  have hs := fixedEvenRoughSupport_squarefree _ _ _ _ _ hd
  have hc : fixedEvenRoughCoefficient (policy t) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) d = (-1 : ℝ) ^ d.primeFactorsList.length := by
    unfold fixedEvenRoughSupport at hd
    unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
    rw [if_pos hd, ArithmeticFunction.moebius_apply_of_squarefree hs]
    change (((-1 : ℤ) ^ d.primeFactorsList.length : ℤ) : ℝ) = _
    push_cast
    rfl
  have hm (s : ℕ) : s * (manuscriptLongWord ⟨t, d⟩).prod = ((t.1 * t.2) * s) * d := by
    rw [long_word_prod hi]
    change s * (t.1 * t.2 * d) = _
    ac_rfl
  unfold manuscriptLongWeight
  dsimp only
  rw [hc]
  simp only [manuscriptAtomBeta, hm]

private theorem mem_manuscriptFineIndex {N p : ℕ} (hN : 1 < N) {tau : ℝ} (htau : 0 < tau)
    (hp : p.Prime) (hcop : ¬ p ∣ N) :
    p ∈ actualPrimeFineLabelFinset N tau (manuscriptFineIndex N tau p) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hNr
  have hlogN := Real.log_pos hNr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hq : 0 ≤ (Real.log (p : ℝ) / Real.log N) / tau :=
    div_nonneg (div_nonneg (Real.log_nonneg hp1) hlogN.le) htau.le
  have hlo := (le_div_iff₀ hlogN).mp ((le_div_iff₀ htau).mp (Nat.floor_le hq))
  have hhi := (div_lt_iff₀ hlogN).mp ((div_lt_iff₀ htau).mp
    (Nat.lt_floor_add_one ((Real.log (p : ℝ) / Real.log N) / tau)))
  refine mem_actualPrimeFineLabelFinset.mpr ⟨hp, hcop, ?_, ?_⟩
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mp
    rw [Real.log_rpow hNpos]
    unfold manuscriptFineIndex
    nlinarith only [hlo]
  · apply (Real.log_lt_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mp
    rw [Real.log_rpow hNpos]
    unfold manuscriptFineIndex
    nlinarith only [hhi]

theorem manuscriptLongWord_two_le (i : ManuscriptLongIndex) : 2 ≤ (manuscriptLongWord i).length := by
  simp [manuscriptLongWord]

def manuscriptLongVector (i : ManuscriptLongIndex) : Fin (manuscriptLongWord i).length → ℕ :=
  fun j => (manuscriptLongWord i)[j.val]

def manuscriptLongStable {mesh : ℕ} (P : CapPlan 5 mesh) (left right seed : ℝ)
    (N : ℕ) (tau delta : ℝ) (i : ManuscriptLongIndex) : Prop :=
  (((manuscriptLongWord i).length : ℝ) + 3) * tau ≤ delta ∧
    actualPrimeTupleLog N (manuscriptLongVector i) ∉
      primeAffineWallStrip (manuscriptAtomWallForms (manuscriptLongWord_two_le i) mesh)
        (manuscriptAtomWallHeights P left right seed) delta

def manuscriptLongStableLabels {mesh : ℕ} (P : CapPlan 5 mesh) (left right seed : ℝ)
    (N : ℕ) (precision tau delta : ℝ) : Finset (List ℕ) :=
  ((manuscriptLongIndices N precision (fun _ => False) (pairPolicy P left right seed N)).filter
    (manuscriptLongStable P left right seed N tau delta)).image (manuscriptLongLabels N tau)

private theorem manuscriptLongIndices_mask (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    manuscriptLongIndices N precision E policy =
      (manuscriptLongIndices N precision (fun _ => False) policy).filter (fun i => ¬ E i.1) := by
  ext i
  simp only [manuscriptLongIndices, Finset.mem_sigma, manuscriptRows, Finset.mem_filter,
    not_false_eq_true, true_and]
  tauto

/-- Each stable label is counted once. Both rejected pieces of the actual
sum retain the same weight as in the full physical-modulus formula. -/
theorem manuscriptLongPrimeSum_stable_cells {mesh : ℕ} (P : CapPlan 5 mesh)
    (left right seed B : ℝ) (N : ℕ) (precision tau delta : ℝ) (E : ℕ × ℕ → Prop) :
    let policy := pairPolicy P left right seed N
    let S := manuscriptLongIndices N precision (fun _ => False) policy
    let labels := manuscriptLongStableLabels P left right seed N precision tau delta
    let key := manuscriptLongLabels N tau
    let W := manuscriptLongWeight B N precision policy
    manuscriptLongPrimeSum B N precision E policy =
      ((∑ ell ∈ labels, ∑ i ∈ S.filter (fun i => key i = ell), W i) +
        ∑ i ∈ S.filter (fun i => key i ∉ labels), W i) -
      ∑ i ∈ S.filter (fun i => E i.1), W i := by
  dsimp only
  let policy := pairPolicy P left right seed N
  let S := manuscriptLongIndices N precision (fun _ => False) policy
  let labels := manuscriptLongStableLabels P left right seed N precision tau delta
  let key := manuscriptLongLabels N tau
  let W := manuscriptLongWeight B N precision policy
  have hmap : ∀ i ∈ S.filter (fun i => key i ∈ labels), key i ∈ labels :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have hfibre (ell : List ℕ) (he : ell ∈ labels) :
      (S.filter (fun i => key i ∈ labels)).filter (fun i => key i = ell) =
        S.filter (fun i => key i = ell) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.symm ▸ he⟩, h.2⟩
  have hstable :
      (∑ ell ∈ labels, ∑ i ∈ S.filter (fun i => key i = ell), W i) =
        ∑ i ∈ S.filter (fun i => key i ∈ labels), W i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap W]
    exact Finset.sum_congr rfl fun ell he => by rw [hfibre ell he]
  change _ = (_ + _) - ∑ i ∈ S.filter (fun i => E i.1), W i
  rw [hstable, Finset.sum_filter_add_sum_filter_not, manuscriptLongPrimeSum_eq_word_sum,
    manuscriptLongIndices_mask]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => E i.1) W
  have h := eq_sub_of_add_eq (add_comm _ _ |>.trans hsplit)
  exact h

private theorem long_word_entries {N : ℕ} (hN : 1 < N) {precision : ℝ}
    (he : 0 < precision) (he8 : precision < 1 / 8) {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    ∀ p ∈ manuscriptLongWord i, p.Prime ∧ ¬ p ∣ N ∧ manuscriptBetaCutoff N precision ≤ (p : ℝ) := by
  have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).1).1
  obtain ⟨hsmall, hlarge⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
  have hsmall' := (mem_chenAdditivePrimeCarrier.mp hsmall).2
  have hlarge' := (mem_chenAdditivePrimeCarrier.mp hlarge).2
  have hgates := (Finset.mem_filter.mp ht).2
  have hw := (manuscriptBeta_gates hN he he8).2.2.trans hgates.1
  have hw' := hw.trans (hgates.2.1.trans_le hgates.2.2.1).le
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hm
  · exact ⟨hlarge'.1, hlarge'.1.coprime_iff_not_dvd.mp hlarge'.2, hw'⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨hsmall'.1, hsmall'.1.coprime_iff_not_dvd.mp hsmall'.2, hw⟩
  have hv := (mem_roughPrimeUniverse.mp ((long_rough_word hi).subset hm)).2
  exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

/-- A single mesh sized from the actual support ceiling makes every
unrepresented active label a wall contribution. -/
theorem manuscriptLongIndex_wall_of_unrepresented {mesh N : ℕ}
    (P : CapPlan 5 mesh) (hP : PlanCeiling P (153 / 256))
    (left right seed : ℝ) (hseed : seed ≤ 153 / 256) (hN : 1 < N)
    {precision tau delta : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8)
    (htau : 0 ≤ tau)
    (hmesh : (153 / 256 / precision ^ 2 + 3) * tau ≤ delta)
    (i : ManuscriptLongIndex)
    (hi : i ∈ manuscriptLongIndices N precision (fun _ => False) (pairPolicy P left right seed N))
    (hbad : manuscriptLongLabels N tau i ∉ manuscriptLongStableLabels P left right seed N
      precision tau delta) :
    actualPrimeTupleLog N (manuscriptLongVector i) ∈
      primeAffineWallStrip (manuscriptAtomWallForms (manuscriptLongWord_two_le i) mesh)
        (manuscriptAtomWallHeights P left right seed) delta := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hNr
  have hlower (ps : List ℕ) (hm : ∀ p ∈ ps, manuscriptBetaCutoff N precision ≤ (p : ℝ)) :
      (N : ℝ) ^ ((ps.length : ℝ) * precision ^ 2) ≤ (ps.prod : ℝ) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          Real.rpow_add hNp, List.prod_cons, Nat.cast_mul]
        rw [mul_comm ((N : ℝ) ^ ((ps.length : ℝ) * precision ^ 2))]
        exact mul_le_mul (hm p (List.mem_cons_self ..))
          (ih (fun q hq => hm q (List.mem_cons_of_mem p hq))) (Real.rpow_nonneg hNp.le _)
          (Nat.cast_nonneg _)
  obtain ⟨hrow, hret⟩ := Finset.mem_sigma.mp hi
  have hupper := manuscriptRows_pairPolicy_marked_rough_le P hP left right seed hseed hN hrow
    (manuscriptBetaCutoff N precision) hret
  have hcap : ((manuscriptLongWord i).length : ℝ) * precision ^ 2 ≤ 153 / 256 := by
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    refine (hlower _ (fun p h => (long_word_entries hN he he8 hi p h).2.2)).trans ?_
    rw [long_word_prod hi]
    exact hupper
  have hrank := (le_div_iff₀ (sq_pos_of_pos he)).mpr hcap
  have hlen : ((manuscriptLongWord i).length : ℝ) + 3 ≤ 153 / 256 / precision ^ 2 + 3 := by
    linarith only [hrank]
  have hwidth := (mul_le_mul_of_nonneg_right hlen htau).trans hmesh
  by_contra hn
  exact hbad (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hwidth, hn⟩, rfl⟩)

private theorem long_label_unique {N p j : ℕ} (hN : 1 < N) {tau : ℝ} (htau : 0 < tau)
    (hp : p ∈ actualPrimeFineLabelFinset N tau j) : manuscriptFineIndex N tau p = j := by
  have hf := mem_actualPrimeFineLabelFinset.mp hp
  have h := mem_manuscriptFineIndex hN htau hf.1 hf.2.1
  by_contra hn
  have hd := actualPrimeFineLabelFinset_disjoint hN.le htau.le hn
  exact Finset.disjoint_left.mp hd h hp

private def indexOfWord (ps : List ℕ) : ManuscriptLongIndex :=
  ⟨(ps.getD 1 0, ps.getD 0 0), (ps.drop 2).prod⟩

private theorem indexOfWord_longWord {N : ℕ} {precision : ℝ} {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    indexOfWord (manuscriptLongWord i) = i := by
  obtain ⟨t, d⟩ := i
  have hs := fixedEvenRoughSupport_squarefree _ _ _ _ _ (Finset.mem_sigma.mp hi).2
  simp [indexOfWord, manuscriptLongWord, Nat.prod_primeFactorsList hs.ne_zero]

private theorem ofFn_getD_of_length {r : ℕ} (ps : List ℕ) (hl : ps.length = r) :
    List.ofFn (fun j : Fin r => ps.getD j.val 0) = ps := by
  subst r
  apply List.ext_getElem
  · simp
  · intro j hj hps
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hps]

private theorem markedCoeff_eq_index {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) (N : ℕ) (precision : ℝ) (ps : List ℕ) (hl : ps.length = r) :
    let i := indexOfWord ps
    manuscriptMarkedRoughCoefficient hr P left right seed N precision
      (fun j => ps.getD j.val 0) =
      if i.1 ∈ manuscriptRows N (fun _ => False) then
        fixedEvenRoughCoefficient (pairPolicy P left right seed N i.1) N (Nat.ceil (cutoff N))
          (manuscriptBetaCutoff N precision) (cutoff N) i.2 else 0 := by
  unfold manuscriptMarkedRoughCoefficient
  rw [ofFn_getD_of_length ps hl]
  rfl

private theorem long_index_mem_of_coefficient {r mesh : ℕ} (hr : 2 ≤ r) (P : CapPlan 5 mesh)
    (left right seed : ℝ) (N : ℕ) (precision : ℝ) (ps : List ℕ) (hl : ps.length = r)
    (hc : manuscriptMarkedRoughCoefficient hr P left right seed N precision
      (fun j => ps.getD j.val 0) ≠ 0) :
    indexOfWord ps ∈ manuscriptLongIndices N precision (fun _ => False)
      (pairPolicy P left right seed N) := by
  rw [markedCoeff_eq_index hr P left right seed N precision ps hl] at hc
  split_ifs at hc with hrow
  · refine Finset.mem_sigma.mpr ⟨hrow, ?_⟩
    by_contra hn
    apply hc
    unfold fixedEvenRoughSupport at hn
    unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
    rw [if_neg hn, Int.cast_zero]
  · exact (hc rfl).elim

private theorem longWord_indexOfWord {N : ℕ} {precision : ℝ} {ps : List ℕ}
    (hl : 2 ≤ ps.length)
    (hs : ps.drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N)) :
    manuscriptLongWord (indexOfWord ps) = ps := by
  have hcan := actual_chosen_eq_canonical N (Nat.ceil (cutoff N))
    (manuscriptBetaCutoff N precision) (cutoff N) (ps.drop 2) hs rfl
  unfold manuscriptLongWord indexOfWord
  dsimp only
  rw [← hcan]
  rcases ps with _ | ⟨p, _ | ⟨q, tail⟩⟩
  · simp at hl
  · simp at hl
  · simp

private theorem long_coefficient_ne_zero {N : ℕ} {precision : ℝ} {E : ℕ × ℕ → Prop}
    {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) :
    fixedEvenRoughCoefficient (policy i.1) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) i.2 ≠ 0 := by
  have hd := (Finset.mem_sigma.mp hi).2
  have hs := fixedEvenRoughSupport_squarefree _ _ _ _ _ hd
  unfold fixedEvenRoughSupport at hd
  unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
  rw [if_pos hd]
  exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hs

private theorem longWord_length_of_labels {N r : ℕ} {tau : ℝ} {i : ManuscriptLongIndex}
    {label : Fin r → ℕ}
    (hi : manuscriptLongLabels N tau i = List.ofFn label) : (manuscriptLongWord i).length = r := by
  simpa only [manuscriptLongLabels, List.length_map, List.length_ofFn] using congrArg List.length hi

private theorem label_getD_of_longWord {N r : ℕ} {tau : ℝ} {i : ManuscriptLongIndex}
    {label : Fin r → ℕ} (hi : manuscriptLongLabels N tau i = List.ofFn label) (j : Fin r) :
    manuscriptFineIndex N tau ((manuscriptLongWord i).getD j.val 0) = label j := by
  have hj : j.val < (manuscriptLongWord i).length := by
    rw [longWord_length_of_labels hi]
    exact j.isLt
  have hword : j.val < (manuscriptLongLabels N tau i).length := by simpa [manuscriptLongLabels] using hj
  have hv := List.getElem_of_eq hi (i := j.val) hword
  simp only [manuscriptLongLabels, List.getElem_map, List.getElem_ofFn] at hv
  simpa only [List.getD_eq_getElem _ _ hj] using hv

private theorem longWord_mem_sorted_box {N r : ℕ} (hN : 1 < N) (hr : 2 ≤ r)
    {precision tau : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8) (htau : 0 < tau)
    {E : ℕ × ℕ → Prop} {policy : (ℕ × ℕ) → List ℕ → Bool} {i : ManuscriptLongIndex}
    (hi : i ∈ manuscriptLongIndices N precision E policy) {label : Fin r → ℕ}
    (heq : manuscriptLongLabels N tau i = List.ofFn label) :
    manuscriptLongWord i ∈ (actualPrimeSlotBox
      (manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩))
      (List.ofFn label)).filter List.SortedGT := by
  refine Finset.mem_filter.mpr ⟨?_, long_word_sorted hi⟩
  rw [actualPrimeSlotBox_mem_iff_forall₂, List.forall₂_iff_get]
  have hlen := longWord_length_of_labels heq
  refine ⟨by simp only [List.length_ofFn, hlen], ?_⟩
  intro j hj₁ hj₂
  let k : Fin r := ⟨j, by simpa only [List.length_ofFn] using hj₁⟩
  let p := (manuscriptLongWord i)[j]
  have ⟨hp, hcop, hw⟩ := long_word_entries hN he he8 hi p (List.getElem_mem hj₂)
  have hk := label_getD_of_longWord heq k
  rw [List.getD_eq_getElem _ _ hj₂] at hk
  change manuscriptFineIndex N tau p = label k at hk
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  apply Finset.mem_filter.mpr
  refine ⟨hk ▸ mem_manuscriptFineIndex hN htau hp hcop, hw, ?_⟩
  by_cases hj : j < 2
  · interval_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right
    right
    have hpos : j - 2 < ((manuscriptLongWord i).drop 2).length := by
      simp only [List.length_drop]
      omega
    have hq : p ∈ (manuscriptLongWord i).drop 2 := by
      have hget := List.getElem_mem hpos
      simpa only [List.getElem_drop, show 2 + (j - 2) = j by omega] using hget
    exact (long_rough_word hi).subset hq

/-- A stable active witness identifies its entire original fibre with the
clipped ordered prime box. The same exact long coefficient is used on
both sides of this finite change of index. -/
theorem manuscriptLongCell_eq_atom {r mesh N : ℕ} (hr : 2 ≤ r)
    (P : CapPlan 5 mesh) (left right seed B : ℝ) (hends : left < right) (hN : 1 < N)
    {precision tau delta : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8)
    (htau : 0 < tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (label : Fin r → ℕ) (x : Fin r → ℕ)
    (hx : ∀ j, x j ∈ actualPrimeFineLabelFinset N tau (label j))
    (hrow : (x ⟨1, by omega⟩, x ⟨0, by omega⟩) ∈ manuscriptRows N (fun _ => False))
    (hxsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta)
    (hc : manuscriptMarkedRoughCoefficient hr P left right seed N precision x ≠ 0) :
    let policy := pairPolicy P left right seed N
    let slots := manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩)
    let F := (manuscriptLongIndices N precision (fun _ => False) policy).filter
      (fun i => manuscriptLongLabels N tau i = List.ofFn label)
    (∑ i ∈ F, manuscriptLongWeight B N precision policy i) =
      ∑ ps ∈ (actualPrimeSlotBox slots (List.ofFn label)).filter List.SortedGT,
        let cy := manuscriptMarkedRoughCoefficient hr P left right seed N precision
          (fun j => ps.getD j.val 0)
        cy * ∑ s ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
          manuscriptAtomBeta N precision cy s *
            (if panModulusCutoff N B < s * ps.prod then
              finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N (s * ps.prod) else 0) := by
  dsimp only
  let policy := pairPolicy P left right seed N
  let S := manuscriptLongIndices N precision (fun _ => False) policy
  let F := S.filter (fun i => manuscriptLongLabels N tau i = List.ofFn label)
  let slots := manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩)
  let box := (actualPrimeSlotBox slots (List.ofFn label)).filter List.SortedGT
  have htδ : tau ≤ delta := by
    have hrn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have ht := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (r : ℝ) + 3 by linarith) htau.le
    simpa only [one_mul] using ht.trans hwidth
  obtain ⟨_, hmarks⟩ := manuscriptMarkedAtom_distinct_labels hr hN P left right seed
    htδ label x hx hrow hxsub haway
  have himage : F.image manuscriptLongWord = box := by
    ext ps
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hiS, hlabel⟩ := Finset.mem_filter.mp hi
      exact longWord_mem_sorted_box hN hr he he8 htau hiS hlabel
    · intro hp
      obtain ⟨hbox, hsort⟩ := Finset.mem_filter.mp hp
      obtain ⟨y, hyps, hy⟩ := manuscriptAtomSlots_vector hr precision tau label ps hbox
      have hyg : (fun j : Fin r => ps.getD j.val 0) = y := by
        funext j
        rw [← hyps, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
          List.getElem_ofFn]
      have hysort : (List.ofFn y).SortedGT := hyps ▸ hsort
      have hysub := manuscriptAtomSlots_rough_sublist hr precision tau label y hy hmarks hysort
      have hyfine : ∀ j, y j ∈ actualPrimeFineLabelFinset N tau (label j) :=
        fun j => (Finset.mem_filter.mp (hy j)).1
      have heq := manuscriptMarkedRoughCoefficient_eq_on_atom hr P left right seed hends hN htau
        hwidth label x y hx hyfine haway hxsub hysub
      have hlen : ps.length = r := by rw [← hyps, List.length_ofFn]
      have hcan := longWord_indexOfWord (hlen ▸ hr) (hyps ▸ hysub)
      have hi := long_index_mem_of_coefficient hr P left right seed N precision ps hlen
        (by rwa [hyg, ← heq])
      have hk : manuscriptLongLabels N tau (indexOfWord ps) = List.ofFn label := by
        rw [manuscriptLongLabels, hcan, ← hyps, List.map_ofFn]
        exact congrArg List.ofFn (funext (fun j => long_label_unique hN htau (hyfine j)))
      exact Finset.mem_image.mpr ⟨indexOfWord ps, Finset.mem_filter.mpr ⟨hi, hk⟩, hcan⟩
  have hinj : Set.InjOn manuscriptLongWord (↑F : Set ManuscriptLongIndex) := by
    intro i hi j hj heq
    simpa only [indexOfWord_longWord (Finset.mem_filter.mp hi).1,
      indexOfWord_longWord (Finset.mem_filter.mp hj).1] using congrArg indexOfWord heq
  change (∑ i ∈ F, manuscriptLongWeight B N precision policy i) = ∑ ps ∈ box, _
  rw [← himage, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hiS, hlabel⟩ := Finset.mem_filter.mp hi
  have hrowi := (Finset.mem_sigma.mp hiS).1
  have hlen := longWord_length_of_labels hlabel
  rw [markedCoeff_eq_index hr P left right seed N precision _ hlen]
  simp only [indexOfWord_longWord hiS, if_pos hrowi, manuscriptLongWeight, policy]

/-- The actual members of a stable fibre give the three grouped factors
with their original factorial, signs and full-modulus test. A witness is
taken from the active original indices of the fibre. -/
theorem manuscriptLongStableCell_eq_convolution {mesh N : ℕ}
    (P : CapPlan 5 mesh) (left right seed B : ℝ) (hends : left < right) (hN : 1 < N)
    {precision tau delta : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8) (htau : 0 < tau)
    (i : ManuscriptLongIndex)
    (hi : i ∈ manuscriptLongIndices N precision (fun _ => False) (pairPolicy P left right seed N))
    (hstable : manuscriptLongStable P left right seed N tau delta i)
    (a b d : List ℕ) (hperm : (a ++ b ++ d).Perm (manuscriptLongLabels N tau i)) :
    let policy := pairPolicy P left right seed N
    let ell := manuscriptLongLabels N tau i
    let F := (manuscriptLongIndices N precision (fun _ => False) policy).filter
      (fun j => manuscriptLongLabels N tau j = ell)
    let c := fixedEvenRoughCoefficient (policy i.1) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) i.2
    let slots := manuscriptAtomSlots N precision tau (manuscriptFineIndex N tau i.1.2)
      (manuscriptFineIndex N tau i.1.1)
    let T₁ := actualPrimeSlotBox slots a
    let T₂ := actualPrimeSlotBox slots b
    let T₃ := actualPrimeSlotBox slots d
    let small := manuscriptAtomSmall N precision
    let test := fun q => if panModulusCutoff N B < q then
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q else 0
    (∑ j ∈ F, manuscriptLongWeight B N precision policy j) =
      c * (∑ u ∈ T₁.image List.prod, ∑ v ∈ T₂.image List.prod,
        ∑ m ∈ smallRoughModuli small (T₃.image List.prod),
          ((a.length.factorial : ℝ) * b.length.factorial * d.length.factorial) *
            actualNormalizedPrimeTupleCoefficient T₁ a.length u *
            actualNormalizedPrimeTupleCoefficient T₂ b.length v *
            smallRoughRho small (T₃.image List.prod)
              (actualNormalizedPrimeTupleCoefficient T₃ d.length)
              (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) m *
            (if Squarefree (u * v * m) then test (u * v * m) else 0)) /
        (actualPrimeFineWordMultiplicity (ell.drop 2) : ℝ) := by
  dsimp only
  let ps := manuscriptLongWord i
  let x := manuscriptLongVector i
  let label := fun j => manuscriptFineIndex N tau (x j)
  have hr := manuscriptLongWord_two_le i
  have hword : List.ofFn x = ps := List.ofFn_getElem
  have hlabel : List.ofFn label = manuscriptLongLabels N tau i := by
    change List.ofFn (manuscriptFineIndex N tau ∘ x) = _
    rw [← List.map_ofFn, hword]
    rfl
  have hx j : x j ∈ actualPrimeFineLabelFinset N tau (label j) := by
    obtain ⟨hp, hcop, _⟩ := long_word_entries hN he he8 hi (x j) (List.getElem_mem j.isLt)
    exact mem_manuscriptFineIndex hN htau hp hcop
  have hrow : (x ⟨1, by omega⟩, x ⟨0, by omega⟩) ∈ manuscriptRows N (fun _ => False) :=
    (Finset.mem_sigma.mp hi).1
  have hxsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) := by
    rw [hword]
    exact long_rough_word hi
  have hg : (fun j : Fin ps.length => ps.getD j.val 0) = x := by
    funext j
    exact List.getD_eq_getElem _ _ j.isLt
  have hcoe : manuscriptMarkedRoughCoefficient hr P left right seed N precision x =
      fixedEvenRoughCoefficient (pairPolicy P left right seed N i.1) N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N) i.2 := by
    rw [← hg, markedCoeff_eq_index hr P left right seed N precision ps rfl]
    simp only [ps, indexOfWord_longWord hi, if_pos (Finset.mem_sigma.mp hi).1]
  have hne : manuscriptMarkedRoughCoefficient hr P left right seed N precision x ≠ 0 := by
    rw [hcoe]
    exact long_coefficient_ne_zero hi
  have horder : (List.ofFn label).Pairwise (· ≥ ·) := by
    have hxs : (List.ofFn x).Pairwise (· > ·) := by
      rw [hword]
      exact (long_word_sorted hi).pairwise
    rw [List.pairwise_ofFn] at hxs ⊢
    intro j k hj
    by_contra! hlt
    exact (not_lt_of_ge (hxs hj).le)
      (actualPrimeFineLabelFinset_prime_lt hN.le htau.le hlt (hx k) (hx j))
  have hparts : (a ++ b ++ d).Perm (List.ofFn label) := hlabel.symm ▸ hperm
  have hcell := manuscriptLongCell_eq_atom hr P left right seed B hends hN he he8 htau
    hstable.1 label x hx hrow hxsub hstable.2 hne
  have hconv := manuscriptMarkedAtom_long_convolution hr P left right seed hends hN htau
    hstable.1 label x hx hrow hxsub hstable.2 horder a b d hparts B
  dsimp only at hcell hconv
  rw [hlabel] at hcell hconv
  rw [hcoe] at hconv
  exact hcell.trans hconv

/-- On the original first-exit policy, the coarse ceiling supplies the
marked rough support and ordinary BV pays half of the allowed signed error.
The remaining long estimate uses exactly the policy used for raw density. -/
theorem manuscriptU6Suppliers_of_pairPolicy_long
    (h : ∀ eta : ℝ, 0 < eta → ∀ error : ℝ, 0 < error →
      ∀ B : ℝ, 0 ≤ B → ∃ (mesh : ℕ) (P : CapPlan 5 mesh) (left right seed : ℝ),
        PlanCeiling P (153 / 256) ∧ seed ≤ 153 / 256 ∧
        (∀ᶠ N : ℕ in Filter.atTop, Even N →
          (manuscriptPrimeHarmonic N - eta * manuscriptMass N) *
            (singularSeries N / Real.log (N : ℝ)) ≤
            ∑ t ∈ manuscriptRows N (fun _ => False),
              manuscriptRawDensity N (pairPolicy P left right seed N t) /
                (Nat.totient (t.1 * t.2) : ℝ)) ∧
        ∃ precisionMax : ℝ, 0 < precisionMax ∧
          ∀ precision : ℝ, 0 < precision → precision < 1 / 8 → precision < precisionMax →
            ∀ᶠ N : ℕ in Filter.atTop, Even N →
              -error * singularNormalization N ≤
                manuscriptLongPrimeSum B N precision (fun _ => False)
                  (pairPolicy P left right seed N)) :
    ManuscriptU6Suppliers := by
  intro eta heta error herror
  obtain ⟨B, hB, hshort⟩ := eventually_manuscript_short_prime_sum_paid (error / 2) (half_pos herror)
  obtain ⟨mesh, P, left, right, seed, hP, hseed, hdensity, precisionMax, hpMax, hlong⟩ :=
    h eta heta (error / 2) (half_pos herror) B hB
  refine ⟨precisionMax, hpMax, ?_⟩
  intro precision hp hp8 hpMax'
  filter_upwards [Filter.eventually_gt_atTop (1 : ℕ), hdensity,
    hlong precision hp hp8 hpMax', hshort] with N hN hd hl hs
  intro hEven
  let policy := pairPolicy P left right seed N
  refine ⟨policy, hd hEven, ?_, ?_⟩
  · intro t ht q hq _
    exact manuscriptRows_pairPolicy_marked_rough_le P hP left right seed hseed hN ht _ hq
  · have hshortN := (abs_le.mp (hs precision hp hp8 (fun _ => False) policy)).1
    linarith only [hshortN, hl hEven]

end

end ImbalancedChen.P5U6CausalLevelGeometry
