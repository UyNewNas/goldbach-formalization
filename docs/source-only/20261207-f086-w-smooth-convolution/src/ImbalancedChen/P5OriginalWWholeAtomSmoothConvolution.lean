import ImbalancedChen.P5OriginalWActualSmoothWeight
import ImbalancedChen.P5OriginalWWholeAtomBetaConvolution

/-!
F086: carry the actual four prefix smooth factors through the already
verified fixed W beta convolution. The same label-normalized gammas,
within-label factorial scalar, beta sign and global squarefree test are
retained. The test H : ℕ → ℝ is carried unchanged. A concrete encoding
of the physical retained-rough selector as a function of this complete
modulus, and the correspondence with the physical fibre sum, are not
supplied here.

The only extra multiplier is the task-specific smoothWeight. This file
does not introduce a weighted Dirichlet-word framework or a coverage/PP
claim. Compilation and kernel status belong to the accompanying checkpoint.
-/

namespace ImbalancedChen.P5Z.OriginalWWholeAtomSmoothConvolution

noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWWholeAtomBetaConvolution
open OriginalWActualSmoothWeight
open SelectedRealEndpointSupport PresievedFineLabelPrimeBoxes
open Part3.ActualWThreeCapacityRun
open ActualNormalizedPrimeLabelCoefficient

/-- The common beta is the same in both branches, so the actual finite
rho fibre transports the prefix smooth multiplier without a new sign or
a repeated factorization-uniqueness proof. -/
private theorem smooth_rho3_eq
    (N cap : ℕ) (w : ℝ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (rough : Finset ℕ) (g beta : ℕ → ℝ)
    (hcut : ∀ i, w ≤ (N : ℝ) ^ aP i) (q : ℕ) :
    smallRoughRho (actualSmallRosserSupport N cap w) rough
        (fun d => smoothWeight N aP bP inner delta fine cell d * g d)
        beta beta q =
      smoothWeight N aP bP inner delta fine cell q *
        smallRoughRho (actualSmallRosserSupport N cap w) rough g beta beta q := by
  unfold smallRoughRho
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx, hprod⟩ := Finset.mem_filter.mp hx
  have he : x.1 ∈ actualSmallRosserSupport N cap w :=
    (Finset.mem_product.mp hx).1
  have hG : smoothWeight N aP bP inner delta fine cell q =
      smoothWeight N aP bP inner delta fine cell x.2 := by
    rw [← hprod, smoothWeight_mul,
      smoothWeight_small (N := N) (cap := cap) (w := w)
        (aP := aP) (bP := bP) (inner := inner) (delta := delta)
        (fine := fine) (cell := cell) (he := he) (hcut := hcut), one_mul]
  simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self, hG]
  ring

/-- The actual smooth multiplier is carried to the same three computed W
groups. Original within-label factorials occur once, and the same common
beta is attached to the third weighted gamma. H remains a function of
the complete modulus; actual selector binding is a separate obligation. -/
theorem W_whole_atom_smooth_beta_regroup {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N B eta bP (fun i => bR (labels i)) A))
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i)
        (labelSet N cap w Z aP bP aR bR j))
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
    let G := smoothWeight N aP bP inner delta fine cell
    let gamma1 := fun q => G q * gamma Q g1 q
    let gamma2 := fun q => G q * gamma Q g2 q
    let gamma3 := fun q => G q * gamma Q g3 q
    let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    let small := actualSmallRosserSupport N cap w
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 gamma3 beta beta
    let F := fun m : ℕ => if Squarefree m then H m else 0
    (∀ q, |gamma1 q| ≤ 1 ∧ |gamma2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r),
      c * beta e * G ps.prod * F (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        (c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
          (actualPrimeLabelBlocksFactorial g2 : ℝ) *
          (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
          gamma1 a * gamma2 b * rho3 m * F (a * b * m) := by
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
  let G := smoothWeight N aP bP inner delta fine cell
  let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
  let small := actualSmallRosserSupport N cap w
  let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
  let rho := smallRoughRho small R3 (gamma Q g3) beta beta
  let rho3 := smallRoughRho small R3 (fun q => G q * gamma Q g3 q) beta beta
  let F := fun m : ℕ => if Squarefree m then H m else 0
  let FG := fun m : ℕ => if Squarefree m then G m * H m else 0
  let C := c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
    (actualPrimeLabelBlocksFactorial g2 : ℝ) * (actualPrimeLabelBlocksFactorial g3 : ℝ)
  change (∀ q, |G q * gamma Q g1 q| ≤ 1 ∧
      |G q * gamma Q g2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r),
      c * beta e * G ps.prod * F (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        C * (G a * gamma Q g1 a) * (G b * gamma Q g2 b) *
          rho3 m * F (a * b * m)
  have hbase := W_whole_atom_beta_regroup N cap B eta w Z betaLevel A
    aP bP aR bR labels (fun m => G m * H m) htrace hdis hcut
  change (∀ q, |gamma Q g1 q| ≤ 1 ∧ |gamma Q g2 q| ≤ 1 ∧ |rho q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r),
      c * beta e * FG (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        C * gamma Q g1 a * gamma Q g2 b * rho m * FG (a * b * m) at hbase
  have hGmul (a b : ℕ) : G (a * b) = G a * G b := by
    exact smoothWeight_mul N aP bP inner delta fine cell a b
  have hGone (e : ℕ) (he : e ∈ small) : G e = 1 := by
    exact smoothWeight_small (N := N) (cap := cap) (w := w)
      (aP := aP) (bP := bP) (inner := inner) (delta := delta)
      (fine := fine) (cell := cell) (he := he) (hcut := hcut)
  have hGabs (q : ℕ) : |G q| ≤ 1 := by
    have h := smoothWeight_bounds N aP bP inner delta fine cell q
    exact (abs_of_nonneg h.1).trans_le h.2
  have hrho (q : ℕ) : rho3 q = G q * rho q :=
    smooth_rho3_eq N cap w aP bP inner delta fine cell R3 (gamma Q g3) beta hcut q
  have hFG (q : ℕ) : FG q = G q * F q := by
    by_cases hq : Squarefree q <;> simp [FG, F, hq]
  have hunit (f : ℕ → ℝ) (q : ℕ) (hf : |f q| ≤ 1) : |G q * f q| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hGabs q) hf (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨hunit (gamma Q g1) q (hbase.1 q).1,
      hunit (gamma Q g2) q (hbase.1 q).2.1, ?_⟩
    rw [hrho]
    exact hunit rho q (hbase.1 q).2.2
  calc
    _ = ∑ e ∈ small, ∑ ps ∈ actualPrimeSlotBox P (wholeLabels r),
        c * beta e * FG (e * ps.prod) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro ps _
      rw [hFG, hGmul, hGone e he, one_mul]
      ring
    _ = ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        C * gamma Q g1 a * gamma Q g2 b * rho m * FG (a * b * m) := hbase.2
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro m _
      rw [hFG, hGmul, hGmul, hrho]
      ring

end
end ImbalancedChen.P5Z.OriginalWWholeAtomSmoothConvolution
