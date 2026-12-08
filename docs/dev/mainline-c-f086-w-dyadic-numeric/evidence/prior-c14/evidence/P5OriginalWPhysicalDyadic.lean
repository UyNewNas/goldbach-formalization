import ImbalancedChen.P5OriginalWPhysicalCoprime
import ImbalancedChen.P5UniqueHalfOpenDyadicFactors

/-!
F086: exact half-open dyadic reassembly of the same actual W atom.

The original scalar, normalized smoothed coefficients, parity-selected
small beta and full retained squarefree test are unchanged. The existing
dyadic reconstruction is transported from the actual product carriers to
the factorCarrier sums used by Part3. No mesh is chosen here, and no
numeric gate, logarithmic chart payment or analytic estimate is asserted.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalDyadic
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWActualSmoothWeight
open OriginalWWholeAtomMediumGates ActualNormalizedPrimeLabelCoefficient
open OriginalWRetainedRoughSelector OriginalWPhysicalSupport
open UniqueHalfOpenDyadicFactors

open private occurrence_set_eq slotBox_map groupBlocks_word raw_coefficient_perm
  from ImbalancedChen.P5OriginalWWholeAtomNormalized

private theorem actual_group_gamma_mem_carrier {r : ℕ}
    (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (word : List (Fin 4 ⊕ Fin r)) {q : ℕ}
    (hq : gamma (labelSet N cap w Z aP bP aR bR)
      (groupBlocks (word.map (occurrenceLabel labels))) q ≠ 0) :
    q ∈ (actualPrimeSlotBox
      (atomSlotSets N cap w Z aP bP aR bR labels) word).image List.prod := by
  let P := atomSlotSets N cap w Z aP bP aR bR labels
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
  obtain ⟨ps, hps⟩ :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hraw)
  obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hps
  exact Finset.mem_image.mpr ⟨ps, hbox, hprod⟩

/-- The only finite-sum transport needed for the three actual factors.
The reconstruction and half-open ownership come from the existing module. -/
private theorem sum_actual_carrier_eq_dyadic
    (S : Finset ℕ) (f H : ℕ → ℝ) (Q : ℝ)
    (hs : ∀ q : ℕ, f q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ Q)
    (hc : ∀ q : ℕ, f q ≠ 0 → q ∈ S) :
    (∑ q ∈ S, f q * H q) =
      ∑ k ∈ indices Q, ∑ q ∈ Part3.factorCarrier (length k), piece f k q * H q := by
  have hz : f 0 = 0 := by
    by_contra h
    have hbad := (hs 0 h).1
    omega
  have hrec := reconstruct f Q hz (fun q hq => (hs q hq).2)
  calc
    _ = ∑ q ∈ S, (∑ k ∈ indices Q, piece f k q) * H q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hrec q]
    _ = ∑ k ∈ indices Q, ∑ q ∈ S, piece f k q * H q := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      let T := Part3.factorCarrier (length k)
      have hleft :
          (∑ q ∈ S ∩ T, piece f k q * H q) = ∑ q ∈ S, piece f k q * H q := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro q hq hnot
        have hp : piece f k q = 0 := by
          by_contra hn
          exact hnot (Finset.mem_inter.mpr ⟨hq, piece_support hn⟩)
        simp only [hp, zero_mul]
      have hright :
          (∑ q ∈ S ∩ T, piece f k q * H q) = ∑ q ∈ T, piece f k q * H q := by
        apply Finset.sum_subset Finset.inter_subset_right
        intro q hq hnot
        have hp : piece f k q = 0 := by
          by_contra hn
          exact hnot (Finset.mem_inter.mpr ⟨hc q (piece_nonzero hn).1, hq⟩)
        simp only [hp, zero_mul]
      exact hleft.symm.trans hright

/-- The literal original Wsum is the finite sum of its uniquely owned
three-factor dyadic blocks, over exactly the displayed Part3 carriers.
Its scalar and complete retained test remain inside the signed identity. -/
theorem actual_W_atom_dyadic_reassembly {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z ell A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (deltaSmooth : ℝ) (fine : ℕ)
    (cell : U1011OriginalFifteenNativeGridCells.Grid fine) (L : ℝ) (H : ℕ → ℝ) :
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
    let R1 := (actualPrimeSlotBox P out.left).image List.prod
    let R2 := (actualPrimeSlotBox P out.middle).image List.prod
    let abc := betaEndpointFactors N B eta bP (fun i => bR (labels i)) A ell
    let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    let scalar := c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
      (actualPrimeLabelBlocksFactorial g2 : ℝ) * (actualPrimeLabelBlocksFactorial g3 : ℝ)
    let Fret := fun q : ℕ => if Squarefree q then retainedRoughTest N cap w Z L H q else 0
    (∑ a ∈ R1, ∑ b ∈ R2, ∑ q ∈ smallRoughModuli small R3,
      scalar * gamma1 a * gamma2 b * rho3 q * Fret (a * b * q)) =
      ∑ k1 ∈ indices abc.1, ∑ k2 ∈ indices abc.2.1, ∑ k3 ∈ indices abc.2.2,
        ∑ a ∈ Part3.factorCarrier (length k1), ∑ b ∈ Part3.factorCarrier (length k2),
          ∑ q ∈ Part3.factorCarrier (length k3),
            scalar * piece gamma1 k1 a * piece gamma2 k2 b * piece rho3 k3 q *
              Fret (a * b * q) := by
  dsimp only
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
  let R1 := (actualPrimeSlotBox P out.left).image List.prod
  let R2 := (actualPrimeSlotBox P out.middle).image List.prod
  let abc := betaEndpointFactors N B eta bP (fun i => bR (labels i)) A ell
  let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
    ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
  let scalar := c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
    (actualPrimeLabelBlocksFactorial g2 : ℝ) * (actualPrimeLabelBlocksFactorial g3 : ℝ)
  let Fret := fun q : ℕ => if Squarefree q then retainedRoughTest N cap w Z L H q else 0
  change (∑ a ∈ R1, ∑ b ∈ R2, ∑ q ∈ smallRoughModuli small R3,
      scalar * gamma1 a * gamma2 b * rho3 q * Fret (a * b * q)) =
    ∑ k1 ∈ indices abc.1, ∑ k2 ∈ indices abc.2.1, ∑ k3 ∈ indices abc.2.2,
      ∑ a ∈ Part3.factorCarrier (length k1), ∑ b ∈ Part3.factorCarrier (length k2),
        ∑ q ∈ Part3.factorCarrier (length k3),
          scalar * piece gamma1 k1 a * piece gamma2 k2 b * piece rho3 k3 q * Fret (a * b * q)
  have hs : (∀ q : ℕ, gamma1 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.1) ∧
      (∀ q : ℕ, gamma2 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.1) ∧
      (∀ q : ℕ, rho3 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.2) :=
    actual_W_atom_coefficient_support N cap B eta w Z ell A aP bP aR bR labels
      inner deltaSmooth fine cell
  have hc1 (q : ℕ) (hq : gamma1 q ≠ 0) : q ∈ R1 :=
    actual_group_gamma_mem_carrier N cap w Z aP bP aR bR labels out.left
      (right_ne_zero_of_mul hq)
  have hc2 (q : ℕ) (hq : gamma2 q ≠ 0) : q ∈ R2 :=
    actual_group_gamma_mem_carrier N cap w Z aP bP aR bR labels out.middle
      (right_ne_zero_of_mul hq)
  have hc3 (q : ℕ) (hq : rho3 q ≠ 0) : q ∈ smallRoughModuli small R3 := by
    by_contra hnot
    exact hq (smallRoughRho_eq_zero_of_not_mem small R3 gamma3 beta beta hnot)
  have hsplit1 (F : ℕ → ℝ) := sum_actual_carrier_eq_dyadic R1 gamma1 F abc.1 hs.1 hc1
  have hsplit2 (F : ℕ → ℝ) := sum_actual_carrier_eq_dyadic R2 gamma2 F abc.2.1 hs.2.1 hc2
  have hsplit3 (F : ℕ → ℝ) :=
    sum_actual_carrier_eq_dyadic (smallRoughModuli small R3) rho3 F abc.2.2 hs.2.2 hc3
  calc
    _ = ∑ a ∈ R1, gamma1 a *
        (∑ b ∈ R2, gamma2 b *
          (∑ q ∈ smallRoughModuli small R3, rho3 q * (scalar * Fret (a * b * q)))) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ k1 ∈ indices abc.1, ∑ a ∈ Part3.factorCarrier (length k1),
        piece gamma1 k1 a *
          (∑ k2 ∈ indices abc.2.1, ∑ b ∈ Part3.factorCarrier (length k2),
            piece gamma2 k2 b *
              (∑ k3 ∈ indices abc.2.2, ∑ q ∈ Part3.factorCarrier (length k3),
                piece rho3 k3 q * (scalar * Fret (a * b * q)))) := by
      rw [hsplit1]
      simp_rw [hsplit2, hsplit3]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k2 _
      calc
        _ = ∑ a ∈ Part3.factorCarrier (length k1), ∑ k3 ∈ indices abc.2.2,
            ∑ b ∈ Part3.factorCarrier (length k2), ∑ q ∈ Part3.factorCarrier (length k3),
              piece gamma1 k1 a *
                (piece gamma2 k2 b * (piece rho3 k3 q * (scalar * Fret (a * b * q)))) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k3 _
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro q _
          ring

end
end ImbalancedChen.P5Z.OriginalWPhysicalDyadic
