import ImbalancedChen.P5OriginalWAllRankMesh

/-!
F086: a fixed total absolute scalar norm for the accepted W atom family.

The mesh and norm budget are selected before N. The exact signed external
coefficient is retained in both the norm and the W sum. Only the actual
allocator's occurrence lengths and existing factorial bounds are used.
The same selected row, rank set, atoms and physical identity are inherited
from OriginalWAllRankMesh. No analytic estimate or formula root is closed.
-/

namespace ImbalancedChen.P5Z.OriginalWScalarNorm

noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenCommonSmallParameters (selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalNearCapRealEndpointGeometry
open OriginalOrdinaryCommonBetaModel OriginalPresievedRoughPrimeSlots
open OriginalPresievedOuterAtomCoefficient OriginalWActualSmoothWeight
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWRetainedRoughSelector
open OriginalWUniformRankMesh ActualNormalizedPrimeLabelCoefficient

open OriginalWAllRankMesh
open SelectedRealEndpointSupport SelectedRealWholeAtomGroups OriginalWRealEndpointCapacities
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion

private theorem W_finish_occurrence_length {r : ℕ}
    (w : Fin 4 ⊕ Fin r → ℝ) (A : ℝ)
    (xs : List (Fin 4 ⊕ Fin r)) (g : Bins (Fin 4 ⊕ Fin r)) :
    let out := finish w A g xs
    out.left.length + out.middle.length + out.right.length =
      g.left.length + g.middle.length + g.right.length + xs.length := by
  dsimp only
  induction xs generalizing g with
  | nil => simp [finish]
  | cons p xs ih =>
      simp only [finish]
      split_ifs
      · simpa [putLeft, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (putLeft g p)
      · simpa [putRight, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (putRight g p)

/- The complete-run induction accounts for the unfinished overflow suffix
directly. A separate public or private Outcome-size API is unnecessary. -/
private theorem W_complete_occurrence_length {r : ℕ}
    (w : Fin 4 ⊕ Fin r → ℝ) (A B C : ℝ)
    (xs : List (Fin 4 ⊕ Fin r)) (g : Bins (Fin 4 ⊕ Fin r)) :
    let out := complete w A B C g xs
    out.left.length + out.middle.length + out.right.length =
      g.left.length + g.middle.length + g.right.length + xs.length := by
  dsimp only
  induction xs generalizing g with
  | nil => simp [complete, run]
  | cons p xs ih =>
      simp only [complete, run]
      split_ifs
      · simpa [complete, putLeft, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (putLeft g p)
      · simpa [complete, putMiddle, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (putMiddle g p)
      · simpa [complete, putRight, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (putRight g p)
      · simpa [putMiddle, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          W_finish_occurrence_length w A xs (putMiddle g p)

private theorem actual_W_group_lengths_le {r : ℕ}
    (N : ℕ) (B : Box) (eta : ℚ)
    (u : Fin 4 → ℝ) (v : Fin r → ℝ) (A : ℝ) :
    let out := groups N B eta u v A
    out.left.length ≤ r + 4 ∧ out.middle.length ≤ r + 4 ∧
      out.right.length ≤ r + 4 := by
  dsimp only
  have hsize := W_complete_occurrence_length (weight N u v) A
    (middleCapacity B eta N) (rightCapacity B eta N A)
    (input r) (initial N u v A)
  have hinit : (initial N u v A).left.length +
      (initial N u v A).middle.length + (initial N u v A).right.length = 2 := by
    unfold initial
    split <;> rfl
  have hinput : (input r).length = r + 2 := by
    simp [input, Nat.add_left_comm, Nat.add_comm]
  change (groups N B eta u v A).left.length +
      (groups N B eta u v A).middle.length +
      (groups N B eta u v A).right.length =
        (initial N u v A).left.length + (initial N u v A).middle.length +
          (initial N u v A).right.length + (input r).length at hsize
  rw [hinit, hinput] at hsize
  omega


private theorem groupBlocks_factorial_le (word : List ℕ) :
    actualPrimeLabelBlocksFactorial (groupBlocks word) ≤ word.length.factorial := by
  have hp :
      actualPrimeLabelBlocksFactorial (groupBlocks word) =
        ∏ i ∈ word.toFinset, (word.count i).factorial := by
    simpa only [actualPrimeLabelBlocksFactorial, groupBlocks, List.map_map,
      Function.comp_def, Finset.sort_toFinset] using
      (List.prod_toFinset (fun i : ℕ => (word.count i).factorial)
        (word.toFinset.sort_nodup (· ≤ ·))).symm
  rw [hp]
  simpa only [List.sum_toFinset_count_eq_length] using
    (Nat.le_of_dvd
      (Nat.factorial_pos (∑ i ∈ word.toFinset, word.count i))
      (Nat.prod_factorial_dvd_factorial_sum word.toFinset word.count))

private theorem actual_W_scalar_abs_le {r : ℕ}
    (N : ℕ) (B : Box) (eta : ℚ)
    (u : Fin 4 → ℝ) (v : Fin r → ℝ) (A : ℝ) (labels : Fin r → ℕ) :
    let out := groups N B eta u v A
    let g1 := groupBlocks (out.left.map (occurrenceLabel labels))
    let g2 := groupBlocks (out.middle.map (occurrenceLabel labels))
    let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
    let c := (-1 : ℝ) ^ r /
      ((∏ i ∈ (List.ofFn labels).toFinset,
        ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    |c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
      (actualPrimeLabelBlocksFactorial g2 : ℝ) *
      (actualPrimeLabelBlocksFactorial g3 : ℝ)| ≤
        (((r + 4).factorial : ℕ) : ℝ) ^ 3 := by
  dsimp only
  let out := groups N B eta u v A
  let a : ℝ := actualPrimeLabelBlocksFactorial
    (groupBlocks (out.left.map (occurrenceLabel labels)))
  let b : ℝ := actualPrimeLabelBlocksFactorial
    (groupBlocks (out.middle.map (occurrenceLabel labels)))
  let d : ℝ := actualPrimeLabelBlocksFactorial
    (groupBlocks (out.right.map (occurrenceLabel labels)))
  let den : ℕ := ∏ i ∈ (List.ofFn labels).toFinset,
    ((List.ofFn labels).count i).factorial
  let c : ℝ := (-1 : ℝ) ^ r / (den : ℝ)
  let M : ℝ := (r + 4).factorial
  change |c * a * b * d| ≤ M ^ 3
  obtain ⟨hleft, hmiddle, hright⟩ := actual_W_group_lengths_le N B eta u v A
  have hfactor (word : List (Fin 4 ⊕ Fin r)) (hword : word.length ≤ r + 4) :
      (actualPrimeLabelBlocksFactorial
        (groupBlocks (word.map (occurrenceLabel labels))) : ℝ) ≤ M := by
    have hnat :
        actualPrimeLabelBlocksFactorial
          (groupBlocks (word.map (occurrenceLabel labels))) ≤ (r + 4).factorial :=
      (groupBlocks_factorial_le _).trans
        (Nat.factorial_le (by simpa only [List.length_map] using hword))
    change (actualPrimeLabelBlocksFactorial
      (groupBlocks (word.map (occurrenceLabel labels))) : ℝ) ≤
        ((r + 4).factorial : ℝ)
    exact_mod_cast hnat
  have ha : a ≤ M := hfactor out.left hleft
  have hb : b ≤ M := hfactor out.middle hmiddle
  have hd : d ≤ M := hfactor out.right hright
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hdenNat : 0 < den :=
    Nat.prod_factorial_pos (List.ofFn labels).toFinset (List.ofFn labels).count
  have hdenpos : (0 : ℝ) < (den : ℝ) := by
    exact_mod_cast hdenNat
  have hden : (1 : ℝ) ≤ (den : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hdenNat)
  have hc : |c| ≤ 1 := by
    dsimp only [c]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg hdenpos.le]
    exact (div_le_one hdenpos).mpr hden
  have hprod : a * b * d ≤ M ^ 3 := by
    calc
      a * b * d ≤ M * M * M :=
        mul_le_mul (mul_le_mul ha hb hb0 hM0) hd hd0 (mul_nonneg hM0 hM0)
      _ = M ^ 3 := by ring
  calc
    |c * a * b * d| = |c| * a * b * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
        abs_of_nonneg hb0, abs_of_nonneg hd0]
    _ ≤ 1 * a * b * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc ha0) hb0) hd0
    _ = a * b * d := by simp only [one_mul]
    _ ≤ M ^ 3 := hprod


/-- The same physical W identity with a nonnegative total absolute scalar
budget fixed before N for exactly its original finite rank and atom sets. -/
theorem exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm
    {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy) :
    ∃ mesh : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 < N →
      ∀ aP bP : Fin 4 → ℝ, (∀ i, aP i ≤ bP i) →
        (∀ i : Fin 3, bP i.succ ≤ aP i.castSucc) →
      ∀ width : ℝ, width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2 →
        (∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i) →
        (∀ i, ((gridBox n j).lo i : ℝ) ≤ bP i) →
        (∀ i, bP i ≤ ((gridBox n j).hi i : ℝ) +
          endpointPadding wPolicy (gridBox n j) eta) →
      ∀ A : ℝ, 1 ≤ A → A ≤ (N : ℝ) ^ (1 / 3 : ℝ) →
      ∀ (inner : Bool) (deltaSmooth : ℝ) (fine : ℕ)
        (cell : U1011OriginalFifteenNativeGridCells.Grid fine) (H : ℕ → ℝ),
      let B := gridBox n j
      let rho := nu * epsilon ^ 2
      let zeta := (cutoffExponent wPolicy B eta : ℝ)
      let ell := (physicalResidual wPolicy B eta : ℝ)
      let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
      let L := U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy B eta N
      let cap := Nat.ceil Z
      let w := (N : ℝ) ^ rho
      let betaLevel := (N : ℝ) ^ (nu * epsilon)
      let R := OriginalPresievedRoughRank.rankBound nu epsilon
      let aR := logPrimeMeshPoint rho zeta mesh
      let bR := fun k : ℕ => aR (k + 1)
      let labels := fun (r : ℕ) (J : Fin r → Fin (mesh + 1)) (i : Fin r) => (J i).val
      let P := fun r J => atomSlotSets N cap w Z aP bP aR bR (labels r J)
      let Q := labelSet N cap w Z aP bP aR bR
      let out := fun r J => groups N B eta bP (fun i => bR (labels r J i)) A
      let R1 := fun r J => (actualPrimeSlotBox (P r J) (out r J).left).image List.prod
      let R2 := fun r J => (actualPrimeSlotBox (P r J) (out r J).middle).image List.prod
      let R3 := fun r J => (actualPrimeSlotBox (P r J) (out r J).right).image List.prod
      let g1 := fun r J => groupBlocks ((out r J).left.map (occurrenceLabel (labels r J)))
      let g2 := fun r J => groupBlocks ((out r J).middle.map (occurrenceLabel (labels r J)))
      let g3 := fun r J => groupBlocks ((out r J).right.map (occurrenceLabel (labels r J)))
      let G := smoothWeight N aP bP inner deltaSmooth fine cell
      let gamma1 := fun r J q => G q * gamma Q (g1 r J) q
      let gamma2 := fun r J q => G q * gamma Q (g2 r J) q
      let gamma3 := fun r J q => G q * gamma Q (g3 r J) q
      let c := fun r J => (-1 : ℝ) ^ r /
        ((∏ i ∈ (List.ofFn (labels r J)).toFinset,
          ((List.ofFn (labels r J)).count i).factorial : ℕ) : ℝ)
      let small := actualSmallRosserSupport N cap w
      let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
      let beta := fun r e => if Even r then actualSmallRosserPlus N cap w betaLevel e
        else actualSmallRosserMinus N cap w betaLevel e
      let rho3 := fun r J => smallRoughRho small (R3 r J) (gamma3 r J) (beta r) (beta r)
      let TP := actualPrimeSlotBox (prefixPrimeSet N aP bP) [0, 1, 2, 3]
      let F := fun q : ℕ => if Squarefree q then H q else 0
      let Fret := fun q : ℕ => if Squarefree q then retainedRoughTest N cap w Z L H q else 0
      let atoms := fun r => PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh
      let Wsum := fun r J =>
        ∑ a ∈ R1 r J, ∑ b ∈ R2 r J, ∑ q3 ∈ smallRoughModuli small (R3 r J),
          (c r J * (actualPrimeLabelBlocksFactorial (g1 r J) : ℝ) *
            (actualPrimeLabelBlocksFactorial (g2 r J) : ℝ) *
            (actualPrimeLabelBlocksFactorial (g3 r J) : ℝ)) *
            gamma1 r J a * gamma2 r J b * rho3 r J q3 * Fret (a * b * q3)
      (∀ r ∈ Finset.range (R + 1), ∀ J ∈ atoms r, ∀ q,
        |gamma1 r J q| ≤ 1 ∧ |gamma2 r J q| ≤ 1 ∧ |rho3 r J q| ≤ 1) ∧
        (∑ e ∈ small, ∑ ts ∈ TP, ∑ d ∈ rough,
          outerSigma n eta j N w (nu * epsilon) aP bP inner deltaSmooth fine cell
            (ts.prod * (e * d)) * F (ts.prod * (e * d))) =
          ∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r, Wsum r J ∧
        (∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r,
          |c r J * (actualPrimeLabelBlocksFactorial (g1 r J) : ℝ) *
            (actualPrimeLabelBlocksFactorial (g2 r J) : ℝ) *
            (actualPrimeLabelBlocksFactorial (g3 r J) : ℝ)|) ≤ C := by
  obtain ⟨mesh, hfixed⟩ := exists_actual_outerSigma_all_rank_mesh_W
    heta hnu heps heBudget j hj hp
  let R := OriginalPresievedRoughRank.rankBound nu epsilon
  let atoms := fun r => PresievedRoughGateMeshReserve.outerCells r
    (nu * epsilon ^ 2) (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
    (physicalResidual wPolicy (gridBox n j) eta : ℝ) mesh
  let C : ℝ := ∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r,
    (((r + 4).factorial : ℕ) : ℝ) ^ 3
  refine ⟨mesh, C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  · intro N hN aP bP hab hsep width hwidth hloP hlo hhi
      A hA hAupper inner deltaSmooth fine cell H
    have hW := hfixed N hN aP bP hab hsep width hwidth hloP hlo hhi
      A hA hAupper inner deltaSmooth fine cell H
    dsimp only at hW ⊢
    refine ⟨hW.1, hW.2, ?_⟩
    apply Finset.sum_le_sum
    intro r _hr
    apply Finset.sum_le_sum
    intro J _hJ
    exact actual_W_scalar_abs_le N (gridBox n j) eta bP
      (fun i => logPrimeMeshPoint (nu * epsilon ^ 2)
        (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ((J i).val + 1))
      A (fun i => (J i).val)

end
end ImbalancedChen.P5Z.OriginalWScalarNorm
