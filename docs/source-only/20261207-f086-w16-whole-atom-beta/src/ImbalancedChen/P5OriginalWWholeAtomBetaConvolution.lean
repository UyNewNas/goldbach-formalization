import ImbalancedChen.P5OriginalWWholeAtomNormalized

/-!
F086: attach the actual common small-prime weight to the third fixed W
group. The rank chooses the beta sign once, before the group convolution.
Global squarefreeness remains in the physical test on the full modulus.
This is the finite convolution identity, not a PP or coverage theorem.
-/
namespace ImbalancedChen.P5Z.OriginalWWholeAtomBetaConvolution
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized
open SelectedRealEndpointSupport PresievedFineLabelPrimeBoxes
open Part3.ActualWThreeCapacityRun
open ActualNormalizedPrimeLabelCoefficient

private theorem group_product_rough {r : ℕ} (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (hcut : ∀ i, w ≤ (N : ℝ) ^ aP i)
    (word : List (Fin 4 ⊕ Fin r)) {q : ℕ}
    (hq : q ∈ (actualPrimeSlotBox (atomSlotSets N cap w Z aP bP aR bR labels) word).image List.prod) :
    RoughPrimeSupportedAt w q := by
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  have hdata (i : Fin 4 ⊕ Fin r) (p : ℕ) (hp : p ∈ P i) :
      Nat.Prime p ∧ w ≤ (p : ℝ) := by
    cases i with
    | inl i =>
      change p ∈ roughPrimeFinset N (Nat.ceil ((N : ℝ) ^ bP i))
        ((N : ℝ) ^ aP i) ((N : ℝ) ^ bP i) at hp
      exact ⟨(mem_roughPrimeFinset.mp hp).2.1,
        (hcut i).trans (mem_roughPrimeFinset.mp hp).2.2.2.1⟩
    | inr i =>
      change p ∈ finePrimeSet N cap w Z (aR (labels i)) (bR (labels i)) at hp
      exact ⟨finePrimeSet_prime hp,
        (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.2.2.1⟩
  obtain ⟨ps, hp, rfl⟩ := Finset.mem_image.mp hq
  have hprime := actualPrimeSlotBox_prime P word (fun i _ p hp => (hdata i p hp).1) ps hp
  have hlow := actualPrimeSlotBox_forall P word (fun p => w ≤ (p : ℝ))
    (fun i _ p hp => (hdata i p hp).2) ps hp
  refine ⟨?_, ?_⟩
  · intro hz
    exact (hprime 0 (List.prod_eq_zero_iff.mp hz)).ne_zero rfl
  · intro p hp'
    have hperm := Nat.primeFactorsList_unique rfl hprime
    exact hlow p (hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp'))

/-- The original fixed W atom, summed over the actual common-beta support,
is the three-factor convolution with beta attached to the third group.
The bound applies also off its physical carrier. -/
theorem W_whole_atom_beta_regroup {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N B eta bP (fun i => bR (labels i)) A))
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i) (labelSet N cap w Z aP bP aR bR j))
    (hcut : ∀ i, w ≤ (N : ℝ) ^ aP i) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let L := occurrenceLabel labels
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let R1 := (actualPrimeSlotBox P out.left).image List.prod
    let R2 := (actualPrimeSlotBox P out.middle).image List.prod
    let R3 := (actualPrimeSlotBox P out.right).image List.prod
    let g1 := groupBlocks (out.left.map L)
    let g2 := groupBlocks (out.middle.map L)
    let g3 := groupBlocks (out.right.map L)
    let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    let small := actualSmallRosserSupport N cap w
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 (gamma Q g3) beta beta
    let F := fun m : ℕ => if Squarefree m then H m else 0
    (∀ q, |gamma Q g1 q| ≤ 1 ∧ |gamma Q g2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r),
      c * beta e * F (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        (c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
          (actualPrimeLabelBlocksFactorial g2 : ℝ) *
          (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
          gamma Q g1 a * gamma Q g2 b * rho3 m * F (a * b * m) := by
  dsimp only
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let Q := labelSet N cap w Z aP bP aR bR
  let L := occurrenceLabel labels
  let out := groups N B eta bP (fun i => bR (labels i)) A
  let R1 := (actualPrimeSlotBox P out.left).image List.prod
  let R2 := (actualPrimeSlotBox P out.middle).image List.prod
  let R3 := (actualPrimeSlotBox P out.right).image List.prod
  let g1 := groupBlocks (out.left.map L)
  let g2 := groupBlocks (out.middle.map L)
  let g3 := groupBlocks (out.right.map L)
  let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
  let small := actualSmallRosserSupport N cap w
  let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
  let rho3 := smallRoughRho small R3 (gamma Q g3) beta beta
  let F := fun m : ℕ => if Squarefree m then H m else 0
  let C := c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
    (actualPrimeLabelBlocksFactorial g2 : ℝ) * (actualPrimeLabelBlocksFactorial g3 : ℝ)
  change (∀ q, |gamma Q g1 q| ≤ 1 ∧ |gamma Q g2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r), c * beta e * F (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        C * gamma Q g1 a * gamma Q g2 b * rho3 m * F (a * b * m)
  have hsmall : ∀ e ∈ small, SmallPrimeSupportedAt w e :=
    fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N cap w he
  have hrough : ∀ d ∈ R3, RoughPrimeSupportedAt w d :=
    fun d hd => group_product_rough N cap w Z aP bP aR bR labels hcut out.right hd
  have hb (e : ℕ) : |beta e| ≤ 1 := by
    unfold beta
    split
    · exact actualSmallRosserPlus_abs_le_one N cap w betaLevel e
    · exact actualSmallRosserMinus_abs_le_one N cap w betaLevel e
  have hnorm (e : ℕ) := W_whole_atom_normalized_regroup N cap B eta w Z betaLevel A
    aP bP aR bR labels e H htrace hdis
  have hgam (q : ℕ) := (hnorm 1).1 q
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨(hgam q).1, (hgam q).2.1, ?_⟩
    by_cases hq : q ∈ smallRoughModuli small R3
    · obtain ⟨⟨e,d⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨he,hd⟩ := Finset.mem_product.mp hmem
      exact abs_smallRoughRho_mul_le_one hsmall hrough (gamma Q g3) beta beta
        (fun j _ => (hgam j).2.2) (fun j _ => hb j) (fun j _ => hb j) he hd
    · have hz := smallRoughRho_eq_zero_of_not_mem small R3 (gamma Q g3) beta beta hq
      change |smallRoughRho small R3 (gamma Q g3) beta beta q| ≤ 1
      rw [hz, abs_zero]
      norm_num
  have hattach (k : ℕ) :
      (∑ d ∈ R3, ∑ e ∈ small, gamma Q g3 d * beta e * F (k * (e * d))) =
        ∑ m ∈ smallRoughModuli small R3, rho3 m * F (k * m) := by
    change _ = ∑ m ∈ smallRoughModuli small R3,
      smallRoughRho small R3 (gamma Q g3) beta beta m * F (k * m)
    rw [sum_smallRoughRho_mul hsmall hrough, Finset.sum_comm]
    rw [smallRoughPairs, Finset.sum_product]
    simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self]
  calc
    _ = ∑ e ∈ small, ∑ a ∈ R1, ∑ b ∈ R2, ∑ d ∈ R3,
        C * gamma Q g1 a * gamma Q g2 b *
          (gamma Q g3 d * beta e * F (a * b * (e * d))) := by
      apply Finset.sum_congr rfl
      intro e _
      have he := (hnorm e).2
      change (∑ ps ∈ actualPrimeSlotBox P (wholeLabels r), c * beta e * F (e * ps.prod)) =
        ∑ a ∈ R1, ∑ b ∈ R2, ∑ d ∈ R3,
          (c * beta e * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
            (actualPrimeLabelBlocksFactorial g2 : ℝ) *
            (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
            gamma Q g1 a * gamma Q g2 b * gamma Q g3 d * F (e * (a * b * d)) at he
      rw [he]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      rw [show e * (a * b * d) = a * b * (e * d) by ac_rfl]
      dsimp only [C]
      ring
    _ = ∑ a ∈ R1, ∑ b ∈ R2, ∑ d ∈ R3, ∑ e ∈ small,
        C * gamma Q g1 a * gamma Q g2 b *
          (gamma Q g3 d * beta e * F (a * b * (e * d))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [← Finset.mul_sum]
      rw [hattach (a*b)]
      simp only [Finset.mul_sum, mul_assoc]

end
end ImbalancedChen.P5Z.OriginalWWholeAtomBetaConvolution
