import ImbalancedChen.P5OriginalWPhysicalSupport

/-!
F086: the original W atom's three actual coefficients retain exclusion
of prime divisors of the same target N. This is the residue-coprimality
coefficient gate required by the original Medium application.

The literal normalized gamma, smooth multiplier, original group words,
beta parity and attached rho3 are preserved. There is no mesh, geometry,
disjointness, squarefree, or analytic input to this pointwise assertion.
The beta-exponent parameter ell is instantiated by nu * epsilon in C10;
it is distinct from C10's local physicalResidual quantity also named ell.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalCoprime
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWActualSmoothWeight
open ActualNormalizedPrimeLabelCoefficient

open private occurrence_set_eq from ImbalancedChen.P5OriginalWWholeAtomNormalized

private theorem actual_labelSet_coprime_target
    (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (i p : ℕ)
    (hp : p ∈ labelSet N cap w Z aP bP aR bR i) : p.Coprime N := by
  unfold labelSet at hp
  split at hp
  · have h := mem_roughPrimeFinset.mp hp
    exact h.2.1.coprime_iff_not_dvd.mpr h.2.2.1
  · have h := mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1
    exact h.2.1.coprime_iff_not_dvd.mpr h.2.2.1

private theorem actual_label_gamma_coprime_target
    (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ)
    (blocks : List (ℕ × ℕ)) {q : ℕ}
    (hq : gamma (labelSet N cap w Z aP bP aR bR) blocks q ≠ 0) :
    q.Coprime N := by
  have hraw : actualPrimeTupleCoefficient
      (actualPrimeSlotBox (labelSet N cap w Z aP bP aR bR)
        (actualPrimeLabelBlocksWord blocks)) q ≠ 0 := by
    intro hz
    apply hq
    unfold gamma
    rw [hz, Nat.cast_zero, zero_div]
  have hfibre : ((actualPrimeSlotBox (labelSet N cap w Z aP bP aR bR)
      (actualPrimeLabelBlocksWord blocks)).filter (fun ps => ps.prod = q)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hraw)
  obtain ⟨ps, hps⟩ := hfibre
  obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hps
  rw [← hprod]
  apply Nat.coprime_list_prod_left_iff.mpr
  exact actualPrimeSlotBox_forall
    (labelSet N cap w Z aP bP aR bR) (actualPrimeLabelBlocksWord blocks)
    (fun p => p.Coprime N)
    (fun i _ p hp => actual_labelSet_coprime_target N cap w Z aP bP aR bR i p hp)
    ps hbox

/-- Every nonzero actual coefficient of the same original W atom is
coprime to the original target. In the Medium application the residue
is the integer N, so its natural absolute value is exactly this N. -/
theorem actual_W_atom_coefficient_coprime_target {r : ℕ}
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
    (∀ q : ℕ, gamma1 q ≠ 0 → q.Coprime N) ∧
    (∀ q : ℕ, gamma2 q ≠ 0 → q.Coprime N) ∧
    (∀ q : ℕ, rho3 q ≠ 0 → q.Coprime N) := by
  dsimp only
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let Q := labelSet N cap w Z aP bP aR bR
  let out := groups N B eta bP (fun i => bR (labels i)) A
  let R3 := (actualPrimeSlotBox P out.right).image List.prod
  let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
  let G := smoothWeight N aP bP inner deltaSmooth fine cell
  let gamma3 := fun q => G q * gamma Q g3 q
  let small := actualSmallRosserSupport N cap w
  let beta := fun e => if Even r then actualSmallRosserPlus N cap w ((N : ℝ) ^ ell) e
    else actualSmallRosserMinus N cap w ((N : ℝ) ^ ell) e
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact actual_label_gamma_coprime_target N cap w Z aP bP aR bR _
      (right_ne_zero_of_mul hq)
  · intro q hq
    exact actual_label_gamma_coprime_target N cap w Z aP bP aR bR _
      (right_ne_zero_of_mul hq)
  · intro q hq
    change smallRoughRho small R3 gamma3 beta beta q ≠ 0 at hq
    have hmem : q ∈ smallRoughModuli small R3 := by
      by_contra hnot
      exact hq (smallRoughRho_eq_zero_of_not_mem small R3 gamma3 beta beta hnot)
    obtain ⟨⟨e, d⟩, hed, hprod⟩ := Finset.mem_image.mp hmem
    obtain ⟨he, hd⟩ := Finset.mem_product.mp hed
    have heN : e.Coprime N := actualSmallRosserSupport_coprime_target N cap w he
    have hdN : d.Coprime N := by
      obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hd
      apply Nat.coprime_list_prod_left_iff.mpr
      apply actualPrimeSlotBox_forall P out.right (fun p => p.Coprime N) ?_ ps hps
      intro i _ p hp
      have hpQ : p ∈ Q (occurrenceLabel labels i) := by
        change p ∈ atomSlotSets N cap w Z aP bP aR bR labels i at hp
        rw [occurrence_set_eq] at hp
        exact hp
      exact actual_labelSet_coprime_target N cap w Z aP bP aR bR _ p hpQ
    rw [← hprod]
    exact Nat.coprime_mul_iff_left.mpr ⟨heN, hdN⟩

end
end ImbalancedChen.P5Z.OriginalWPhysicalCoprime
