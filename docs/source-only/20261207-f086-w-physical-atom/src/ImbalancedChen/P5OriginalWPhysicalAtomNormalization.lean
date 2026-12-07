import ImbalancedChen.P5OriginalWRetainedRoughSelector

/-!
F086: the same fixed label atom, with each original retained rough integer
counted once. The original within-label factorial cancels its exact raw
Cartesian fibre; the physical rough rank supplies the same sign and beta.
This does not assert coverage by the whole rank/label atom family.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization
noncomputable section
open Classical
open scoped BigOperators
open OriginalWRetainedRoughSelector OriginalWWholeAtomSmoothConvolution
open OriginalWActualSmoothWeight OriginalWWholeAtomCoefficientRegroup
open OriginalWWholeAtomGroups OriginalWWholeAtomNormalized OriginalWWholeAtomBetaConvolution
open OriginalOrdinaryCommonBetaModel OriginalPresievedRoughPrimeSlots
open PresievedFineLabelPrimeBoxes SelectedRealEndpointSupport
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank.BoxCertificates
open Part3.ActualWThreeCapacityRun ActualNormalizedPrimeLabelCoefficient

private theorem slotBox_map {α β : Type*} (P : β → Finset ℕ)
    (f : α → β) (word : List α) :
    actualPrimeSlotBox P (word.map f) = actualPrimeSlotBox (P ∘ f) word := by
  induction word with
  | nil => rfl
  | cons i word ih => simp only [List.map_cons, actualPrimeSlotBox, Function.comp_apply, ih]

private theorem slotBox_sum_append {α : Type*} (P : α → Finset ℕ)
    (left right : List α) (F : List ℕ → ℝ) :
    (∑ ps ∈ actualPrimeSlotBox P (left ++ right), F ps) =
      ∑ ts ∈ actualPrimeSlotBox P left, ∑ rs ∈ actualPrimeSlotBox P right, F (ts ++ rs) := by
  induction left generalizing F with
  | nil => simp [actualPrimeSlotBox]
  | cons i left ih =>
    rw [List.cons_append, actualPrimeSlotBox_sum_cons, actualPrimeSlotBox_sum_cons]
    apply Finset.sum_congr rfl
    intro p _
    exact ih (fun ps => F (p :: ps))

/-- The exact original within-label factorial on a squarefree rough
product of this actual fine-label word. The word may have repeated or
nonadjacent equal labels. No total-slot factorial or new multinomial
identity is introduced; the old disjoint-label Mobius fibre supplies it. -/
theorem rough_fine_word_squarefree_coefficient
    (N cap : ℕ) (w Z : ℝ) (aR bR : ℕ → ℝ) (word : List ℕ)
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (finePrimeSet N cap w Z (aR i) (bR i))
        (finePrimeSet N cap w Z (aR j) (bR j)))
    (d : ℕ)
    (hd : d ∈ (actualPrimeSlotBox
      (fun i => finePrimeSet N cap w Z (aR i) (bR i)) word).image List.prod)
    (hsf : Squarefree d) :
    actualPrimeTupleCoefficient
      (actualPrimeSlotBox (fun i => finePrimeSet N cap w Z (aR i) (bR i)) word) d =
        ∏ i ∈ word.toFinset, (word.count i).factorial := by
  classical
  let Q := fun i => finePrimeSet N cap w Z (aR i) (bR i)
  let blocks := groupBlocks word
  let M := ∏ i ∈ word.toFinset, (word.count i).factorial
  have hcount (L : List ℕ) (h : L.Nodup) (i : ℕ) :
      (L.flatMap (fun j => List.replicate (word.count j) j)).count i =
        if i ∈ L then word.count i else 0 := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨hj, hL⟩ := List.nodup_cons.mp h
      simp only [List.flatMap_cons, List.count_append, List.count_replicate,
        ih hL, List.mem_cons]
      by_cases he : j = i
      · subst j
        simp [hj]
      · have he' : i ≠ j := Ne.symm he
        simp [he, he']
  have hperm : (actualPrimeLabelBlocksWord blocks).Perm word := by
    rw [List.perm_iff_count]
    intro i
    have h := hcount (word.toFinset.sort (· ≤ ·)) (Finset.sort_nodup _ _) i
    simp only [blocks, groupBlocks, actualPrimeLabelBlocksWord, List.flatMap_map]
    rw [h]
    simp only [Finset.mem_sort, List.mem_toFinset]
    by_cases hi : i ∈ word
    · simp [hi]
    · simp [hi, List.count_eq_zero_of_not_mem hi]
  have hblocksDis : blocks.Pairwise (fun b c => Disjoint (Q b.1) (Q c.1)) := by
    dsimp only [blocks, groupBlocks]
    rw [List.pairwise_map]
    exact (Finset.sort_nodup word.toFinset (· ≤ ·)).imp (fun h => hdis _ _ h)
  have hM : actualPrimeLabelBlocksFactorial blocks = M := by
    change actualPrimeLabelBlocksFactorial (groupBlocks word) = M
    unfold groupBlocks actualPrimeLabelBlocksFactorial
    simp only [List.map_map, Function.comp_def]
    have hs : (word.toFinset.sort (· ≤ ·)).toFinset = word.toFinset := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_sort]
    simpa only [hs, M] using
      (List.prod_toFinset (fun i => (word.count i).factorial)
        (Finset.sort_nodup word.toFinset (· ≤ ·))).symm
  have hcoef :
      actualPrimeTupleCoefficient (actualPrimeSlotBox Q (actualPrimeLabelBlocksWord blocks)) d =
        actualPrimeTupleCoefficient (actualPrimeSlotBox Q word) d := by
    have h := actualPrimeSlotBox_product_sum_perm Q hperm
      (fun n => if n = d then (1 : ℝ) else 0)
    have hsum (T : Finset (List ℕ)) :
        (∑ ps ∈ T, if ps.prod = d then (1 : ℝ) else 0) =
          (actualPrimeTupleCoefficient T d : ℝ) := by
      rw [← Finset.sum_filter]
      simp [actualPrimeTupleCoefficient]
    rw [hsum, hsum] at h
    exact_mod_cast h
  have hmem (T : Finset (List ℕ)) :
      d ∈ T.image List.prod ↔ 0 < actualPrimeTupleCoefficient T d := by
    constructor
    · intro hdT
      obtain ⟨ps, hps, hp⟩ := Finset.mem_image.mp hdT
      exact Finset.card_pos.mpr ⟨ps, Finset.mem_filter.mpr ⟨hps, hp⟩⟩
    · intro hpos
      obtain ⟨ps, hps⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_image.mpr ⟨ps, (Finset.mem_filter.mp hps).1,
        (Finset.mem_filter.mp hps).2⟩
  have hdBlocks :
      d ∈ (actualPrimeSlotBox Q (actualPrimeLabelBlocksWord blocks)).image List.prod := by
    apply (hmem _).mpr
    rw [hcoef]
    exact (hmem _).mp hd
  have hf := actualPrimeLabelBlocks_moebius_fibre_disjoint Q blocks 1 d
    (fun _ _ _ hp => finePrimeSet_prime hp) hblocksDis
  simp only [one_mul, if_pos hdBlocks, hcoef, hM] at hf
  have hmu : (ArithmeticFunction.moebius d : ℝ) ≠ 0 := by
    exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsf
  have hMpos : 0 < M := by
    rw [← hM]
    exact actualPrimeLabelBlocksFactorial_pos blocks
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hMpos
  have hreal := mul_left_cancel₀ hmu ((div_eq_iff hMne).mp hf)
  exact_mod_cast hreal


private theorem rough_product_rank {r N cap d : ℕ} {w Z : ℝ}
    (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (hd : d ∈ (actualPrimeSlotBox
      (fun i => finePrimeSet N cap w Z (aR i) (bR i)) (List.ofFn labels)).image List.prod)
    (hsf : Squarefree d) : d.primeFactors.card = r := by
  obtain ⟨ps, hps, hprod⟩ := Finset.mem_image.mp hd
  have hp := actualPrimeSlotBox_prime
    (fun i => finePrimeSet N cap w Z (aR i) (bR i)) (List.ofFn labels)
    (fun _ _ _ h => finePrimeSet_prime h) ps hps
  have hperm := Nat.primeFactorsList_unique hprod hp
  calc
    d.primeFactors.card = d.primeFactorsList.length := by
      rw [← Nat.toFinset_factors]
      exact List.toFinset_card_of_nodup hsf.nodup_primeFactorsList
    _ = ps.length := hperm.length_eq.symm
    _ = r := by simpa using actualPrimeSlotBox_length _ (List.ofFn labels) ps hps

private theorem prefix_list_realization {r N cap : ℕ} {w Z : ℝ}
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (ps : List ℕ)
    (hps : ps ∈ actualPrimeSlotBox (atomSlotSets N cap w Z aP bP aR bR labels)
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]) :
    ∃ t ∈ actualPrimeBoxTuples N aP bP, ps = List.ofFn t := by
  revert hps
  induction ps using List.ofFnRec with
  | h k t =>
    intro hps
    have hlen := actualPrimeSlotBox_length _ _ _ hps
    have hk : k = 4 := by simpa using hlen
    subst k
    refine ⟨t, ?_, rfl⟩
    have hword : ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] : List (Fin 4 ⊕ Fin r)) =
        List.ofFn (fun i : Fin 4 => Sum.inl i) := by rfl
    rw [hword] at hps
    have hmem := (mem_primeSlotBox_ofFn _ _ t).mp hps
    apply mem_actualPrimeBoxTuples_iff.mpr
    intro i
    exact (mem_roughPrimeFinset_iff_of_cutoff_le_cap (Nat.le_ceil _)).mp (hmem i)

/-- Exact fixed-label physical sum: every retained rough integer is
counted once. Rank and beta are the physical d-rank, identified with the
original fixed word length inside the proof. The full squarefree test
and original retained support stay in place. -/
theorem retained_whole_slots_eq_physical_atom {r : ℕ}
    (N cap : ℕ) (w Z L betaLevel : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (H : ℕ → ℝ)
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i)
        (labelSet N cap w Z aP bP aR bR j))
    (hwZ : w ≤ Z) (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let TP := actualPrimeSlotBox P [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
    let DR := (actualPrimeSlotBox
      (fun i => finePrimeSet N cap w Z (aR i) (bR i)) (List.ofFn labels)).image List.prod
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let G := smoothWeight N aP bP inner delta fine cell
    let beta := fun k e => if Even k then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let M := (∏ i ∈ (List.ofFn labels).toFinset, ((List.ofFn labels).count i).factorial : ℕ)
    let F := fun m : ℕ => if Squarefree m then H m else 0
    (∑ e ∈ small, ∑ ps ∈ (actualPrimeSlotBox P (wholeLabels r)).filter
        (fun ps => (ps.drop 4).prod ∈ rough),
      ((-1 : ℝ) ^ r / M) * beta r e * G ps.prod * F (e * ps.prod)) =
      ∑ e ∈ small, ∑ ts ∈ TP, ∑ d ∈ rough.filter (fun d => d ∈ DR),
        (-1 : ℝ) ^ d.primeFactors.card * beta d.primeFactors.card e *
          G (ts.prod * (e * d)) * F (ts.prod * (e * d)) := by
  dsimp only
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let R := fun i => finePrimeSet N cap w Z (aR i) (bR i)
  let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
  let TR := actualPrimeSlotBox R (List.ofFn labels)
  let DR := TR.image List.prod
  let front : List (Fin 4 ⊕ Fin r) := [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
  let tail : List (Fin 4 ⊕ Fin r) := (List.finRange r).map Sum.inr
  have htail : actualPrimeSlotBox P tail = TR := by
    unfold tail
    rw [slotBox_map]
    have hw : List.ofFn labels = (List.finRange r).map labels := by
      simp [List.finRange, Function.comp_def]
    rw [show TR = actualPrimeSlotBox R (List.ofFn labels) from rfl, hw, slotBox_map]
    rfl
  have hdisR : ∀ i j : ℕ, i ≠ j → Disjoint (R i) (R j) := by
    intro i j hij
    have h := hdis (4 + i) (4 + j) (by omega)
    simpa [R, labelSet, show ¬ 4 + i < 4 by omega, show ¬ 4 + j < 4 by omega] using h
  have hM : (((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Finset.prod_pos (fun i _ => Nat.factorial_pos _))
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_filter]
  change (∑ ps ∈ actualPrimeSlotBox P (front ++ tail), _) = _
  rw [slotBox_sum_append]
  apply Finset.sum_congr rfl
  intro ts hts
  have hlen : ts.length = 4 := by
    simpa [front] using actualPrimeSlotBox_length P front ts hts
  have hdrop (rs : List ℕ) : (ts ++ rs).drop 4 = rs := by
    rw [← hlen]
    simp
  simp only [hdrop, List.prod_append, htail]
  let K := fun d : ℕ => if d ∈ rough then
    ((-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) *
      (if Even r then actualSmallRosserPlus N cap w betaLevel e
        else actualSmallRosserMinus N cap w betaLevel e) *
      smoothWeight N aP bP inner delta fine cell (ts.prod * d) *
      (if Squarefree (e * (ts.prod * d)) then H (e * (ts.prod * d)) else 0)
    else 0
  change (∑ rs ∈ TR, K rs.prod) = _
  rw [actualPrimeTuple_sum_by_product TR K]
  dsimp only [K]
  have heG := smoothWeight_small N aP bP inner delta fine cell he
    (fun i => hwZ.trans (hcut i))
  have hfull (d : ℕ) : e * (ts.prod * d) = ts.prod * (e * d) := by ac_rfl
  have hG (d : ℕ) :
      smoothWeight N aP bP inner delta fine cell (ts.prod * (e * d)) =
        smoothWeight N aP bP inner delta fine cell (ts.prod * d) := by
    rw [← hfull, smoothWeight_mul, heG, one_mul]
  have hfilter : DR.filter (fun d => d ∈ rough) = rough.filter (fun d => d ∈ DR) := by
    ext d
    simp [and_comm]
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdr : d ∈ rough
  · have hsf := fixedRoughSupport_squarefree (ordinaryRetainOdd L) N cap w Z hdr
    have hcoef := rough_fine_word_squarefree_coefficient N cap w Z aR bR
      (List.ofFn labels) hdisR d hd hsf
    have hrank := rough_product_rank aR bR labels hd hsf
    rw [if_pos hdr, hcoef, if_pos hdr, hrank, hG, hfull]
    field_simp [hM]
  · simp [hdr]

open U1011OriginalSixteenCommonSmallParameters (selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalPresievedOuterAtomCoefficient
open OriginalPresievedOuterSmoothRow

/-- A literal actual outerSigma atom, restricted only to the product
image of this fixed original rough label word, has the accepted W triple
representation. Every retained d is counted once; all row parameters,
rank signs, beta, original factorials and complete-modulus tests agree.
This is not the still-open sum over the entire rank/label atom family. -/
theorem actual_outerSigma_fixed_atom_W {n N r : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : Grid n) (hj : j ∈ selectedCells n)
    (aP bP : Fin 4 → ℝ)
    (hsep : ∀ i : Fin 3, bP i.succ ≤ aP i.castSucc)
    (hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ aP i)
    (aR bR : ℕ → ℝ) (labels : Fin r → ℕ) (A : ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N (gridBox n j) eta bP (fun i => bR (labels i)) A)) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let cap := Nat.ceil Z
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    let betaLevel := (N : ℝ) ^ (nu * epsilon)
    (∀ i k : ℕ, i ≠ k →
      Disjoint (labelSet N cap w Z aP bP aR bR i)
        (labelSet N cap w Z aP bP aR bR k)) →
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let TP := actualPrimeSlotBox P [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
    let DR := (actualPrimeSlotBox
      (fun i => finePrimeSet N cap w Z (aR i) (bR i)) (List.ofFn labels)).image List.prod
    let out := groups N (gridBox n j) eta bP (fun i => bR (labels i)) A
    let R1 := (actualPrimeSlotBox P out.left).image List.prod
    let R2 := (actualPrimeSlotBox P out.middle).image List.prod
    let R3 := (actualPrimeSlotBox P out.right).image List.prod
    let g1 := groupBlocks (out.left.map (occurrenceLabel labels))
    let g2 := groupBlocks (out.middle.map (occurrenceLabel labels))
    let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
    let G := smoothWeight N aP bP inner delta fine cell
    let gamma1 := fun q => G q * gamma Q g1 q
    let gamma2 := fun q => G q * gamma Q g2 q
    let gamma3 := fun q => G q * gamma Q g3 q
    let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 gamma3 beta beta
    let F := fun m : ℕ => if Squarefree m then H m else 0
    let Fret := fun m : ℕ => if Squarefree m then retainedRoughTest N cap w Z L H m else 0
    (∀ q, |gamma1 q| ≤ 1 ∧ |gamma2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
      (∑ e ∈ small, ∑ ts ∈ TP, ∑ d ∈ rough.filter (fun d => d ∈ DR),
        outerSigma n eta j N w (nu * epsilon) aP bP inner delta fine cell
          (ts.prod * (e * d)) * F (ts.prod * (e * d))) =
        ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
          (c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
            (actualPrimeLabelBlocksFactorial g2 : ℝ) *
            (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
            gamma1 a * gamma2 b * rho3 m * Fret (a * b * m) := by
  dsimp only
  intro hdis
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let cap := Nat.ceil Z
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  let betaLevel := (N : ℝ) ^ (nu * epsilon)
  have hwZ : w ≤ Z :=
    (OriginalPresievedOuterAtomArithmetic.common_parameters_on_selected_cell
      hN hnu heps heBudget j hj).1
  have hzcut (i : Fin 4) : Z ≤ (N : ℝ) ^ aP i :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (hcut i)
  have hW := W_whole_atom_retained_smooth_beta_regroup N cap (gridBox n j) eta
    w Z betaLevel A L aP bP aR bR labels inner delta fine cell H htrace hdis hwZ hzcut
  refine ⟨hW.1, ?_⟩
  rw [← hW.2, retained_whole_slots_eq_physical_atom N cap w Z L betaLevel
    aP bP aR bR labels inner delta fine cell H hdis hwZ hzcut]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro ts hts
  apply Finset.sum_congr rfl
  intro d hd
  have hdr := (Finset.mem_filter.mp hd).1
  obtain ⟨t, ht, rfl⟩ := prefix_list_realization aP bP aR bR labels ts hts
  rw [List.prod_ofFn]
  have hsigma := actual_outerSigma_eq_rank_beta_smooth hN heta hnu heps heBudget
    j hj aP bP hsep hcut t ht inner delta fine cell he hdr
  have hG := smoothWeight_actual_physical_product aP bP inner delta fine cell
    (prefixPrimeSet_disjoint_of_alphabet N cap w Z aP bP aR bR hdis)
    hwZ hzcut t ht he hdr
  rw [hsigma, hG]

end
end ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization
