import ImbalancedChen.P5OriginalWUniformRankMesh

/-!
F086: sum the accepted fixed-rank W identities on the same selected row.

The original rank bound covers the entire retained rough support. One
mesh is fixed before N, and finite fiberwise summation removes only the
rank filter. The physical coefficient, signed scalars, beta parity,
smooth factors, squarefree test and retained-rough test are unchanged.

This is the finite-rank assembly required before the original analytic
estimate. Total scalar norm, prefix/policy coverage, wall budgets and the
actual SW/PP/density estimate remain separate obligations.
-/

namespace ImbalancedChen.P5Z.OriginalWAllRankMesh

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

/-- The complete retained rough sum on the original selected W row is a
finite sum of the original atoms, using one mesh chosen before N. Rank
zero and the maximal allowed rank are both included. -/
theorem exists_actual_outerSigma_all_rank_mesh_W
    {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy) :
    ∃ mesh : ℕ,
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
          ∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r, Wsum r J := by
  obtain ⟨mesh, hRank, hfixed⟩ := exists_actual_outerSigma_uniform_rank_mesh_W
    heta hnu heps heBudget j hj hp
  refine ⟨mesh, ?_⟩
  intro N hN aP bP hab hsep width hwidth hloP hlo hhi
    A hA hAupper inner deltaSmooth fine cell H
  dsimp only
  constructor
  · intro r hr
    exact (hfixed N hN r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
      aP bP hab hsep width hwidth hloP hlo hhi A hA hAupper
      inner deltaSmooth fine cell H).1
  · let B := gridBox n j
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy B eta N
    let cap := Nat.ceil Z
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    let R := OriginalPresievedRoughRank.rankBound nu epsilon
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let TP := actualPrimeSlotBox (prefixPrimeSet N aP bP) [0, 1, 2, 3]
    let term := fun (e : ℕ) (ts : List ℕ) (d : ℕ) =>
      outerSigma n eta j N w (nu * epsilon) aP bP inner deltaSmooth fine cell
        (ts.prod * (e * d)) *
          (if Squarefree (ts.prod * (e * d)) then H (ts.prod * (e * d)) else 0)
    change (∑ e ∈ small, ∑ ts ∈ TP, ∑ d ∈ rough, term e ts d) = _
    calc
      _ = ∑ r ∈ Finset.range (R + 1), ∑ e ∈ small, ∑ ts ∈ TP,
          ∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), term e ts d := by
        symm
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _he
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ts _hts
        exact Finset.sum_fiberwise_of_maps_to (s := rough)
          (t := Finset.range (R + 1)) (g := fun d => d.primeFactors.card)
          (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le (hRank N hN d hd)))
          (term e ts)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        exact (hfixed N hN r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
          aP bP hab hsep width hwidth hloP hlo hhi A hA hAupper
          inner deltaSmooth fine cell H).2

end
end ImbalancedChen.P5Z.OriginalWAllRankMesh
