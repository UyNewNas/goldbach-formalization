import ImbalancedChen.P5OriginalWWholeAtomCoefficientRegroup
import ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient

/-!
F086: the actual W16 fixed slots, with the literal within-label factorials.
The marked prefix keeps four distinct labels; repeated rough labels retain
their original multiplicity. All raw coefficients are transported to the
same computed group words. No signed PP, coverage, or density is claimed.
-/
namespace ImbalancedChen.P5Z.OriginalWWholeAtomNormalized
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open SelectedRealEndpointSupport PresievedFineLabelPrimeBoxes
open Part3.ActualWThreeCapacityRun
open ActualNormalizedPrimeLabelCoefficient

def occurrenceLabel {r : ℕ} (labels : Fin r → ℕ) : Fin 4 ⊕ Fin r → ℕ :=
  Sum.elim Fin.val (fun i => 4 + labels i)

def labelSet (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (i : ℕ) : Finset ℕ :=
  if h : i < 4 then
    roughPrimeFinset N (Nat.ceil ((N : ℝ) ^ bP ⟨i,h⟩))
      ((N : ℝ) ^ aP ⟨i,h⟩) ((N : ℝ) ^ bP ⟨i,h⟩)
  else finePrimeSet N cap w Z (aR (i-4)) (bR (i-4))

private theorem occurrence_set_eq {r : ℕ} (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ) :
    atomSlotSets N cap w Z aP bP aR bR labels =
      labelSet N cap w Z aP bP aR bR ∘ occurrenceLabel labels := by
  funext i
  cases i with
  | inl i => simp [atomSlotSets, labelSet, occurrenceLabel, i.isLt]
  | inr i =>
      simp [atomSlotSets, labelSet, occurrenceLabel, show ¬ 4 + labels i < 4 by omega]

private theorem labelSet_prime (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (i p : ℕ)
    (hp : p ∈ labelSet N cap w Z aP bP aR bR i) : Nat.Prime p := by
  unfold labelSet at hp
  split at hp
  · exact (mem_roughPrimeFinset.mp hp).2.1
  · exact finePrimeSet_prime hp

/-- Actual literal group blocks, not freely supplied multiplicities. -/
def groupBlocks (word : List ℕ) : List (ℕ × ℕ) :=
  (word.toFinset.sort (· ≤ ·)).map (fun i => (i, word.count i))

private theorem count_repeated_blocks (word L : List ℕ) (h : L.Nodup) (i : ℕ) :
    (L.flatMap (fun j => List.replicate (word.count j) j)).count i =
      if i ∈ L then word.count i else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
      obtain ⟨hj,hL⟩ := List.nodup_cons.mp h
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hL, List.mem_cons]
      by_cases he : j = i
      · subst j
        simp [hj]
      · have he' : i ≠ j := Ne.symm he
        simp [he, he']

private theorem groupBlocks_word (word : List ℕ) :
    (actualPrimeLabelBlocksWord (groupBlocks word)).Perm word := by
  rw [List.perm_iff_count]
  intro i
  have h := count_repeated_blocks word (word.toFinset.sort (· ≤ ·))
    (Finset.sort_nodup _ _) i
  simp only [groupBlocks, actualPrimeLabelBlocksWord, List.flatMap_map] 
  rw [h]
  simp only [Finset.mem_sort, List.mem_toFinset]
  by_cases hi : i ∈ word
  · simp [hi]
  · simp [hi, List.count_eq_zero_of_not_mem hi]

private theorem groupBlocks_disjoint (P : ℕ → Finset ℕ) (word : List ℕ)
    (hdis : ∀ i j : ℕ, i ≠ j → Disjoint (P i) (P j)) :
    (groupBlocks word).Pairwise (fun b c => Disjoint (P b.1) (P c.1)) := by
  unfold groupBlocks
  rw [List.pairwise_map]
  exact (Finset.sort_nodup word.toFinset (· ≤ ·)).imp (fun h => hdis _ _ h)

private theorem slotBox_map {α : Type*} (P : ℕ → Finset ℕ) (L : α → ℕ)
    (word : List α) : actualPrimeSlotBox (P ∘ L) word =
      actualPrimeSlotBox P (word.map L) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      simp only [actualPrimeSlotBox, List.map_cons, Function.comp_apply, ih]

private theorem raw_coefficient_perm (P : ℕ → Finset ℕ) {l k : List ℕ}
    (h : l.Perm k) (q : ℕ) :
    actualPrimeTupleCoefficient (actualPrimeSlotBox P l) q =
      actualPrimeTupleCoefficient (actualPrimeSlotBox P k) q := by
  have he := actualPrimeSlotBox_product_sum_perm P h (fun m => if m = q then (1 : ℝ) else 0)
  have hs (T : Finset (List ℕ)) :
      (∑ ps ∈ T, (if ps.prod = q then (1 : ℝ) else 0)) =
        (actualPrimeTupleCoefficient T q : ℝ) := by
    rw [← Finset.sum_filter]
    simp [actualPrimeTupleCoefficient]
  rw [hs, hs] at he
  exact_mod_cast he

/-- The existing gamma bound on the exact computed occurrence group.
The disjointness premise is the original common-alphabet geometry. -/
theorem actual_group_gamma {r : ℕ} (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i) (labelSet N cap w Z aP bP aR bR j))
    (word : List (Fin 4 ⊕ Fin r)) (q : ℕ) :
    let P := labelSet N cap w Z aP bP aR bR
    let blocks := groupBlocks (word.map (occurrenceLabel labels))
    let T := actualPrimeSlotBox (atomSlotSets N cap w Z aP bP aR bR labels) word
    |gamma P blocks q| ≤ 1 ∧
      (actualPrimeTupleCoefficient T q : ℝ) =
        (actualPrimeLabelBlocksFactorial blocks : ℝ) * gamma P blocks q := by
  dsimp only
  let P := labelSet N cap w Z aP bP aR bR
  let L := occurrenceLabel labels
  let blocks := groupBlocks (word.map L)
  have hprime : ∀ b ∈ blocks, ∀ p ∈ P b.1, Nat.Prime p := by
    intro b _ p hp
    exact labelSet_prime N cap w Z aP bP aR bR b.1 p hp
  have hb := gamma_abs_le_one P blocks hprime (groupBlocks_disjoint P _ hdis) q
  refine ⟨hb, ?_⟩
  rw [occurrence_set_eq, slotBox_map]
  have hperm := (groupBlocks_word (word.map L)).symm
  rw [raw_coefficient_perm P hperm q]
  change _ = (actualPrimeLabelBlocksFactorial blocks : ℝ) * gamma P blocks q
  have hM : (0 : ℝ) < actualPrimeLabelBlocksFactorial blocks := by
    exact_mod_cast actualPrimeLabelBlocksFactorial_pos blocks
  unfold gamma
  field_simp [hM.ne']
  rfl

/-- Exact normalized W16 triple convolution for a fixed beta factor. The
scalar has the three original within-label factorial products, not the
factorial of any whole group length. -/
theorem W_whole_atom_normalized_regroup {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (e : ℕ) (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N B eta bP (fun i => bR (labels i)) A))
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i) (labelSet N cap w Z aP bP aR bR j)) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let L := occurrenceLabel labels
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let T1 := actualPrimeSlotBox P out.left
    let T2 := actualPrimeSlotBox P out.middle
    let T3 := actualPrimeSlotBox P out.right
    let g1 := groupBlocks (out.left.map L)
    let g2 := groupBlocks (out.middle.map L)
    let g3 := groupBlocks (out.right.map L)
    let c := ((-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset, ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) *
      (if Even r then actualSmallRosserPlus N cap w betaLevel e
        else actualSmallRosserMinus N cap w betaLevel e)
    let F := fun m : ℕ => if Squarefree (e * m) then H (e * m) else 0
    (∀ q, |gamma Q g1 q| ≤ 1 ∧ |gamma Q g2 q| ≤ 1 ∧ |gamma Q g3 q| ≤ 1) ∧
    (∑ ps ∈ actualPrimeSlotBox P (wholeLabels r), c * F ps.prod) =
      ∑ a ∈ T1.image List.prod, ∑ b ∈ T2.image List.prod, ∑ d ∈ T3.image List.prod,
        (c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
          (actualPrimeLabelBlocksFactorial g2 : ℝ) *
          (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
          gamma Q g1 a * gamma Q g2 b * gamma Q g3 d * F (a * b * d) := by
  dsimp only
  let out := groups N B eta bP (fun i => bR (labels i)) A
  have h1 (q : ℕ) := actual_group_gamma N cap w Z aP bP aR bR labels hdis out.left q
  have h2 (q : ℕ) := actual_group_gamma N cap w Z aP bP aR bR labels hdis out.middle q
  have h3 (q : ℕ) := actual_group_gamma N cap w Z aP bP aR bR labels hdis out.right q
  refine ⟨fun q => ⟨(h1 q).1, (h2 q).1, (h3 q).1⟩, ?_⟩
  rw [W_whole_atom_signed_fibre_regroup N cap B eta w Z betaLevel A aP bP aR bR labels e H htrace]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  rw [(h1 a).2, (h2 b).2, (h3 d).2]
  ring

end
end ImbalancedChen.P5Z.OriginalWWholeAtomNormalized
