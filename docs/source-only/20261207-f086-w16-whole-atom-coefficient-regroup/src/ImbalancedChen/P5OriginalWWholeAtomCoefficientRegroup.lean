import ImbalancedChen.P5OriginalWWholeAtomGroups
import ImbalancedChen.ActualFrozenSlotCoefficientRegrouping
import ImbalancedChen.P5PresievedFineLabelPrimeBoxes
import ImbalancedChen.ActualSmallRosser

/-!
SOURCE_ONLY / UNCOMPILED / ZERO FORMAL CREDIT.
F086, 1106 coefficient appendix 176--216. The fixed W run, not a
tuplewise allocation, transports every slot occurrence to its actual
three-group Cartesian box. The literal residual-label multiplicity,
rank sign, common small-prime beta coefficient and full-product
squarefree test remain unchanged. The equality below is the raw
Cartesian fibre regrouping for a fixed beta factor, not yet the
normalized group gamma or the identity with the physical outerSigma.
Base: 367ad7f6589e8fcfaba336e5510ef29967c23d6e.
-/

namespace ImbalancedChen.P5Z.OriginalWWholeAtomCoefficientRegroup
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank.BoxCertificates
open OriginalWWholeAtomGroups
open SelectedRealEndpointSupport
open Part3.ActualWThreeCapacityRun
open PresievedFineLabelPrimeBoxes
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

private theorem trace_occurrence_perm {α : Type*} [DecidableEq α]
    {g out : Bins α} {xs : List α} (h : Trace g xs out) :
    (out.left ++ out.middle ++ out.right).Perm
      (g.left ++ g.middle ++ g.right ++ xs) := by
  rw [List.perm_iff_count]
  intro i
  induction h with
  | nil g => simp
  | left g p h ih =>
      simp only [putLeft, List.count_append, List.count_cons, List.count_nil] at ih ⊢
      omega
  | middle g p h ih =>
      simp only [putMiddle, List.count_append, List.count_cons, List.count_nil] at ih ⊢
      omega
  | right g p h ih =>
      simp only [putRight, List.count_append, List.count_cons, List.count_nil] at ih ⊢
      omega

/-- htrace is supplied by the already verified actual_W_whole_atom_monomials,
not a new arithmetic hypothesis. -/
theorem W_whole_atom_occurrence_partition {r : ℕ} (N : ℕ) (B : Box) (eta : ℚ)
    (u : LogFour) (v : Fin r → ℝ) (A : ℝ)
    (htrace : Trace (initial N u v A) (input r) (groups N B eta u v A)) :
    let out := groups N B eta u v A
    (out.left ++ out.middle ++ out.right).Perm (wholeLabels r) := by
  have hi : ((initial N u v A).left ++ (initial N u v A).middle ++
      (initial N u v A).right).Perm (seed r) := by
    unfold initial
    split
    · exact List.Perm.swap (Sum.inl 0) (Sum.inl 1) []
    · exact List.Perm.refl _
  have hw : seed r ++ input r = wholeLabels r := rfl
  exact (trace_occurrence_perm htrace).trans (hw ▸ hi.append_right (input r))

/-- Use the exact prefix-slot prime sets underlying actualPrimeBoxTuples
and the existing rough finePrimeSet, with a common N exclusion. -/
def atomSlotSets {r : ℕ} (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ) :
    Fin 4 ⊕ Fin r → Finset ℕ :=
  Sum.elim
    (fun i => roughPrimeFinset N (Nat.ceil ((N : ℝ) ^ bP i))
      ((N : ℝ) ^ aP i) ((N : ℝ) ^ bP i))
    (fun i => finePrimeSet N cap w Z (aR (labels i)) (bR (labels i)))

/-- Exact raw product-fibre regrouping of a fixed W16 atom with a fixed
small factor. The original residual factorial is used only once; marked
prefix slots do not receive an extra factorial. The group factors here
are raw coefficients, not claimed to be one-bounded. -/
theorem W_whole_atom_signed_fibre_regroup {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (e : ℕ) (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N B eta bP (fun i => bR (labels i)) A)) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let T1 := actualPrimeSlotBox P out.left
    let T2 := actualPrimeSlotBox P out.middle
    let T3 := actualPrimeSlotBox P out.right
    let c := ((-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset, ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) *
      (if Even r then actualSmallRosserPlus N cap w betaLevel e
        else actualSmallRosserMinus N cap w betaLevel e)
    let F := fun m : ℕ => if Squarefree (e * m) then H (e * m) else 0
    (∑ ps ∈ actualPrimeSlotBox P (wholeLabels r), c * F ps.prod) =
      ∑ a ∈ T1.image List.prod, ∑ b ∈ T2.image List.prod, ∑ d ∈ T3.image List.prod,
        c * (actualPrimeTupleCoefficient T1 a : ℝ) *
          (actualPrimeTupleCoefficient T2 b : ℝ) *
          (actualPrimeTupleCoefficient T3 d : ℝ) * F (a * b * d) := by
  dsimp only
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let out := groups N B eta bP (fun i => bR (labels i)) A
  let c := ((-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset, ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) *
      (if Even r then actualSmallRosserPlus N cap w betaLevel e
        else actualSmallRosserMinus N cap w betaLevel e)
  let F := fun m : ℕ => if Squarefree (e * m) then H (e * m) else 0
  have hp := W_whole_atom_occurrence_partition N B eta bP
    (fun i => bR (labels i)) A htrace
  rw [← actualPrimeSlotBox_product_sum_perm P hp (fun n => c * F n)]
  rw [List.append_assoc]
  rw [actualPrimeSlotBox_product_sum_append P out.left (out.middle ++ out.right)
    (fun n => c * F n)]
  have hright (a : ℕ) := actualPrimeSlotBox_product_sum_append P out.middle out.right
    (fun n => c * F (a * n))
  simp_rw [hright]
  change (∑ ps ∈ actualPrimeSlotBox P out.left,
      ∑ qs ∈ actualPrimeSlotBox P out.middle, ∑ rs ∈ actualPrimeSlotBox P out.right,
        c * F (ps.prod * (qs.prod * rs.prod))) =
      ∑ a ∈ (actualPrimeSlotBox P out.left).image List.prod,
        ∑ b ∈ (actualPrimeSlotBox P out.middle).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox P out.right).image List.prod,
            c * (actualPrimeTupleCoefficient (actualPrimeSlotBox P out.left) a : ℝ) *
              (actualPrimeTupleCoefficient (actualPrimeSlotBox P out.middle) b : ℝ) *
              (actualPrimeTupleCoefficient (actualPrimeSlotBox P out.right) d : ℝ) * F (a * b * d)
  -- Unit normalization (0! = 1) extracts the raw-fibre specialization
  -- of the already proved identity; this is not a group-length claim.
  simpa only [Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    actualNormalizedPrimeTupleCoefficient, mul_assoc] using
    actualPrimeTuple_threeGroup_sum_normalized
      (actualPrimeSlotBox P out.left) (actualPrimeSlotBox P out.middle)
      (actualPrimeSlotBox P out.right) 0 0 0 c F

end
end ImbalancedChen.P5Z.OriginalWWholeAtomCoefficientRegroup
