import ImbalancedChen.P5OriginalWScalarNorm
import ImbalancedChen.P5OriginalWWholeAtomMediumGates

/-!
F086: actual coefficient support for the existing original W atom.

This connects the literal normalized, smoothed gamma1/gamma2 and
beta-attached rho3 to the exact betaEndpointFactors already used by the
accepted whole-atom Medium numeric gates. The same original group words
and repeated-label factorials are preserved. The beta cutoff is extracted
from a nonzero beta term, never from the larger candidate modulus set.

The bound requires no mesh budget, trace or disjointness input, so it
applies directly to the same mesh supplied by the accepted C10 theorem.
No retained-selector removal, wall/collision budget or analytic estimate
is proved here.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalSupport
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWActualSmoothWeight
open OriginalWWholeAtomMediumGates ActualNormalizedPrimeLabelCoefficient
open PresievedFineLabelPrimeBoxes Part3.ActualWThreeCapacityRun

open private occurrence_set_eq slotBox_map groupBlocks_word raw_coefficient_perm
  from ImbalancedChen.P5OriginalWWholeAtomNormalized

private theorem actual_group_gamma_support {r : ℕ}
    (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (word : List (Fin 4 ⊕ Fin r)) {q : ℕ}
    (hq : gamma (labelSet N cap w Z aP bP aR bR)
      (groupBlocks (word.map (occurrenceLabel labels))) q ≠ 0) :
    0 < q ∧ (q : ℝ) ≤
      wp (SelectedRealWholeAtomGroups.weight N bP (fun i => bR (labels i))) word := by
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let W := SelectedRealWholeAtomGroups.weight N bP (fun i => bR (labels i))
  have hcoeff :
      actualPrimeTupleCoefficient
        (actualPrimeSlotBox (labelSet N cap w Z aP bP aR bR)
          (actualPrimeLabelBlocksWord (groupBlocks (word.map (occurrenceLabel labels))))) q =
        actualPrimeTupleCoefficient (actualPrimeSlotBox P word) q := by
    dsimp only [P]
    rw [occurrence_set_eq, slotBox_map]
    exact raw_coefficient_perm (labelSet N cap w Z aP bP aR bR)
      (groupBlocks_word (word.map (occurrenceLabel labels))) q
  have hraw : actualPrimeTupleCoefficient (actualPrimeSlotBox P word) q ≠ 0 := by
    intro hz
    apply hq
    unfold gamma
    rw [hcoeff, hz, Nat.cast_zero, zero_div]
  have hfibre : ((actualPrimeSlotBox P word).filter (fun ps => ps.prod = q)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hraw)
  obtain ⟨ps, hps⟩ := hfibre
  obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hps
  have hprime : ∀ i ∈ word, ∀ p ∈ P i, Nat.Prime p := by
    intro i _ p hp
    cases i with
    | inl i => exact (mem_roughPrimeFinset.mp hp).2.1
    | inr i => exact finePrimeSet_prime hp
  have hsize : ∀ i (p : ℕ), p ∈ P i → (p : ℝ) ≤ W i := by
    intro i p hp
    cases i with
    | inl i => exact (mem_roughPrimeFinset.mp hp).2.2.2.2.le
    | inr i => exact (Finset.mem_filter.mp hp).2.2.le
  let upper := fun i : Fin 4 ⊕ Fin r => Nat.floor (W i)
  have hboxUpper : ps.prod ≤ (word.map upper).prod :=
    actualPrimeSlotBox_prod_le_upper P upper word
      (fun i _ p hp => Nat.le_floor (hsize i p hp)) ps hbox
  have hfloor : ∀ i : Fin 4 ⊕ Fin r, (upper i : ℝ) ≤ W i := by
    intro i
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  refine ⟨?_, ?_⟩
  · rw [← hprod]
    exact List.prod_pos (fun p hp => (actualPrimeSlotBox_prime P word hprime ps hbox p hp).pos)
  · change (q : ℝ) ≤ wp W word
    calc
      (q : ℝ) ≤ (((word.map upper).prod : ℕ) : ℝ) := by
        exact_mod_cast (hprod ▸ hboxUpper)
      _ = (word.map (fun i => (upper i : ℝ))).prod := by
        simpa only [Nat.coe_castRingHom, List.map_map, Function.comp_def] using
          (map_list_prod (Nat.castRingHom ℝ) (word.map upper))
      _ ≤ wp W word :=
        List.prod_map_le_prod_map₀ (fun i => (upper i : ℝ)) W
          (fun _ _ => Nat.cast_nonneg _) (fun i _ => hfloor i)


private theorem actual_W_rho3_support_of_group_support {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (deltaSmooth : ℝ) (fine : ℕ)
    (cell : U1011OriginalFifteenNativeGridCells.Grid fine)
    (rightUpper : ℝ)
    (hgamma3 : ∀ q : ℕ,
      gamma (labelSet N cap w Z aP bP aR bR)
        (groupBlocks ((groups N B eta bP (fun i => bR (labels i)) A).right.map
          (occurrenceLabel labels))) q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ rightUpper) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let R3 := (actualPrimeSlotBox P out.right).image List.prod
    let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
    let G := smoothWeight N aP bP inner deltaSmooth fine cell
    let gamma3 := fun q => G q * gamma Q g3 q
    let small := actualSmallRosserSupport N cap w
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 gamma3 beta beta
    ∀ q : ℕ, rho3 q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ betaLevel * rightUpper := by
  dsimp only
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let Q := labelSet N cap w Z aP bP aR bR
  let out := groups N B eta bP (fun i => bR (labels i)) A
  let R3 := (actualPrimeSlotBox P out.right).image List.prod
  let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
  let G := smoothWeight N aP bP inner deltaSmooth fine cell
  let gamma3 := fun q => G q * gamma Q g3 q
  let small := actualSmallRosserSupport N cap w
  let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
    else actualSmallRosserMinus N cap w betaLevel e
  change ∀ q : ℕ, smallRoughRho small R3 gamma3 beta beta q ≠ 0 →
    0 < q ∧ (q : ℝ) ≤ betaLevel * rightUpper
  intro q hq
  have hterm : ∃ x ∈ (smallRoughPairs small R3).filter
      (fun x : ℕ × ℕ => x.1 * x.2 = q),
      smallRoughPairCoefficient gamma3 beta beta x ≠ 0 := by
    by_contra hnone
    apply hq
    unfold smallRoughRho
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hnonzero
    exact hnone ⟨x, hx, hnonzero⟩
  obtain ⟨⟨e, d⟩, hed, hnonzero⟩ := hterm
  have heq : e * d = q := (Finset.mem_filter.mp hed).2
  have hmul : gamma3 d * beta e ≠ 0 := by
    simpa only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self] using hnonzero
  have hd : gamma Q g3 d ≠ 0 := by
    intro hz
    exact hmul (by simp only [gamma3, hz, mul_zero, zero_mul])
  have he : beta e ≠ 0 := by
    intro hz
    exact hmul (by rw [hz, mul_zero])
  have hactive : (e : ℝ) < betaLevel ∧ SmallPrimeSupportedAt w e := by
    dsimp only [beta] at he
    split_ifs at he
    · exact (actualSmallRosserPlus_active he).2
    · exact (actualSmallRosserMinus_active he).2
  have hbeta := hactive.1
  have hlevel : 0 ≤ betaLevel := (Nat.cast_nonneg e).trans hbeta.le
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hactive.2.1) (hgamma3 d hd).1
  · calc
      (q : ℝ) = (e : ℝ) * (d : ℝ) := by exact_mod_cast heq.symm
      _ ≤ betaLevel * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hbeta.le (Nat.cast_nonneg d)
      _ ≤ betaLevel * rightUpper :=
        mul_le_mul_of_nonneg_left (hgamma3 d hd).2 hlevel


/-- The literal three coefficients of the existing W atom are supported
under the original beta-attached endpoint factors. This pointwise support
statement works for the very same mesh chosen in C10; it requires no new
geometric, disjointness or analytic premise. -/
theorem actual_W_atom_coefficient_support {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z ell A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (deltaSmooth : ℝ) (fine : ℕ)
    (cell : U1011OriginalFifteenNativeGridCells.Grid fine) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let R3 := (actualPrimeSlotBox P out.right).image List.prod
    let g1 := groupBlocks (out.left.map (occurrenceLabel labels))
    let g2 := groupBlocks (out.middle.map (occurrenceLabel labels))
    let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
    let G := smoothWeight N aP bP inner deltaSmooth fine cell
    let gamma1 := fun q => G q * gamma Q g1 q
    let gamma2 := fun q => G q * gamma Q g2 q
    let gamma3 := fun q => G q * gamma Q g3 q
    let small := actualSmallRosserSupport N cap w
    let betaLevel := (N : ℝ) ^ ell
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 gamma3 beta beta
    let abc := betaEndpointFactors N B eta bP (fun i => bR (labels i)) A ell
    (∀ q : ℕ, gamma1 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.1) ∧
    (∀ q : ℕ, gamma2 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.1) ∧
    (∀ q : ℕ, rho3 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.2) := by
  dsimp only
  let out := groups N B eta bP (fun i => bR (labels i)) A
  let W := SelectedRealWholeAtomGroups.weight N bP (fun i => bR (labels i))
  have hgroup (word : List (Fin 4 ⊕ Fin r)) (q : ℕ)
      (hq : smoothWeight N aP bP inner deltaSmooth fine cell q *
        gamma (labelSet N cap w Z aP bP aR bR)
          (groupBlocks (word.map (occurrenceLabel labels))) q ≠ 0) :
      0 < q ∧ (q : ℝ) ≤ wp W word :=
    actual_group_gamma_support N cap w Z aP bP aR bR labels word
      (right_ne_zero_of_mul hq)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have h := hgroup out.left q hq
    exact ⟨Nat.succ_le_of_lt h.1, h.2⟩
  · intro q hq
    have h := hgroup out.middle q hq
    exact ⟨Nat.succ_le_of_lt h.1, h.2⟩
  · intro q hq
    have h := actual_W_rho3_support_of_group_support N cap B eta w Z
      ((N : ℝ) ^ ell) A aP bP aR bR labels inner deltaSmooth fine cell
      (wp W out.right)
      (fun d hd => actual_group_gamma_support N cap w Z aP bP aR bR labels out.right hd)
      q hq
    exact ⟨Nat.succ_le_of_lt h.1, h.2⟩

end
end ImbalancedChen.P5Z.OriginalWPhysicalSupport
