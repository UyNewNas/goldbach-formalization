import ImbalancedChen.P5OriginalWPhysicalAtomFamily
import ImbalancedChen.P5OriginalWWholeAtomGeometry

/-!
F086: the original fixed-rank physical rough family on a selected W row
has the accepted W representation on every original outer mesh cell.
The existing endpoint and xi reserves supply the actual computed trace
and alphabet disjointness; neither is a caller-supplied family premise.
Original crossing cells, rough retention, full-modulus squarefreeness,
the physical rank sign, common beta and label factorials are unchanged.
No uniform sum over ranks, prefix-family coverage or wall/PP estimate is
asserted here.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW

noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalNearCapRealEndpointGeometry
open OriginalOrdinaryCommonBetaModel OriginalPresievedOuterAtomCoefficient
open OriginalWActualSmoothWeight OriginalWWholeAtomCoefficientRegroup
open OriginalWWholeAtomGroups OriginalWWholeAtomNormalized
open OriginalWRetainedRoughSelector
open OriginalWPhysicalAtomNormalization OriginalWPhysicalAtomFamily
open OriginalWWholeAtomGeometry
open ActualNormalizedPrimeLabelCoefficient

/-- The literal fixed-rank outerSigma sum is the finite sum of the
original W triple coefficients. The same geometric budget works for all
original outer rough cells at this rank, including crossing cells and
the empty rank. The three coefficient bounds remain atomwise. -/
theorem actual_outerSigma_fixed_rank_mesh_W
    {n N r : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy)
    (aP bP : Fin 4 → ℝ) (hab : ∀ i, aP i ≤ bP i)
    (hsep : ∀ i : Fin 3, bP i.succ ≤ aP i.castSucc)
    (width : ℝ)
    (hwidth : width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2)
    (hloP : ∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i)
    (hlo : ∀ i, ((gridBox n j).lo i : ℝ) ≤ bP i)
    (hhi : ∀ i, bP i ≤ ((gridBox n j).hi i : ℝ) +
      endpointPadding wPolicy (gridBox n j) eta)
    (mesh : ℕ)
    (hmesh : ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
        (delta wPolicy (gridBox n j) eta : ℝ))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    (inner : Bool) (deltaSmooth : ℝ) (fine : ℕ)
    (cell : U1011OriginalFifteenNativeGridCells.Grid fine) (H : ℕ → ℝ) :
    let B := gridBox n j
    let rho := nu * epsilon ^ 2
    let zeta := (cutoffExponent wPolicy B eta : ℝ)
    let ell := (physicalResidual wPolicy B eta : ℝ)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy B eta N
    let cap := Nat.ceil Z
    let w := (N : ℝ) ^ rho
    let betaLevel := (N : ℝ) ^ (nu * epsilon)
    let aR := logPrimeMeshPoint rho zeta mesh
    let bR := fun k : ℕ => aR (k + 1)
    let labels := fun (J : Fin r → Fin (mesh + 1)) (i : Fin r) => (J i).val
    let P := fun J => atomSlotSets N cap w Z aP bP aR bR (labels J)
    let Q := labelSet N cap w Z aP bP aR bR
    let out := fun J => groups N B eta bP (fun i => bR (labels J i)) A
    let R1 := fun J => (actualPrimeSlotBox (P J) (out J).left).image List.prod
    let R2 := fun J => (actualPrimeSlotBox (P J) (out J).middle).image List.prod
    let R3 := fun J => (actualPrimeSlotBox (P J) (out J).right).image List.prod
    let g1 := fun J => groupBlocks ((out J).left.map (occurrenceLabel (labels J)))
    let g2 := fun J => groupBlocks ((out J).middle.map (occurrenceLabel (labels J)))
    let g3 := fun J => groupBlocks ((out J).right.map (occurrenceLabel (labels J)))
    let G := smoothWeight N aP bP inner deltaSmooth fine cell
    let gamma1 := fun J q => G q * gamma Q (g1 J) q
    let gamma2 := fun J q => G q * gamma Q (g2 J) q
    let gamma3 := fun J q => G q * gamma Q (g3 J) q
    let c := fun J => (-1 : ℝ) ^ r /
      ((∏ i ∈ (List.ofFn (labels J)).toFinset,
        ((List.ofFn (labels J)).count i).factorial : ℕ) : ℝ)
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := fun J => smallRoughRho small (R3 J) (gamma3 J) beta beta
    let TP := actualPrimeSlotBox (prefixPrimeSet N aP bP) [0, 1, 2, 3]
    let F := fun q : ℕ => if Squarefree q then H q else 0
    let Fret := fun q : ℕ => if Squarefree q then retainedRoughTest N cap w Z L H q else 0
    let atoms := PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh
    let Wsum := fun J =>
      ∑ a ∈ R1 J, ∑ b ∈ R2 J, ∑ q3 ∈ smallRoughModuli small (R3 J),
        (c J * (actualPrimeLabelBlocksFactorial (g1 J) : ℝ) *
          (actualPrimeLabelBlocksFactorial (g2 J) : ℝ) *
          (actualPrimeLabelBlocksFactorial (g3 J) : ℝ)) *
          gamma1 J a * gamma2 J b * rho3 J q3 * Fret (a * b * q3)
    (∀ J ∈ atoms, ∀ q, |gamma1 J q| ≤ 1 ∧ |gamma2 J q| ≤ 1 ∧ |rho3 J q| ≤ 1) ∧
      (∑ e ∈ small, ∑ ts ∈ TP,
        ∑ d ∈ rough.filter (fun d => d.primeFactors.card = r),
          outerSigma n eta j N w (nu * epsilon) aP bP inner deltaSmooth fine cell
            (ts.prod * (e * d)) * F (ts.prod * (e * d))) =
        ∑ J ∈ atoms, Wsum J := by
  dsimp only
  let B := gridBox n j
  let rho := nu * epsilon ^ 2
  let zeta := (cutoffExponent wPolicy B eta : ℝ)
  let ell := (physicalResidual wPolicy B eta : ℝ)
  let aR := logPrimeMeshPoint rho zeta mesh
  let bR := fun k : ℕ => aR (k + 1)
  let atoms := PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hpars := rational_parameters wPolicy B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta
  have hxi : (0 : ℝ) < (xi wPolicy B eta : ℝ) := by
    exact_mod_cast hpars.2.2.2.1
  have hzle : zeta ≤ (B.lo 3 : ℝ) - (xi wPolicy B eta : ℝ) := by
    dsimp [zeta, cutoffExponent]
    exact_mod_cast min_le_left (B.lo 3 - xi wPolicy B eta)
      (physicalResidual wPolicy B eta / (2 + U1011OriginalSixteenNearCapBoxProfiles.rho wPolicy B eta))
  have hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ aP i := by
    intro i
    rw [hp]
    change zeta ≤ aP i
    have hh := hloP i
    have hw := hwidth
    change width ≤ (xi wPolicy B eta : ℝ) / 2 at hw
    linarith
  have hatom (J : Fin r → Fin (mesh + 1)) (hJ : J ∈ atoms) := by
    have hg := actual_W_halfopen_atom_preconditions hN eta heta nu epsilon
      hnu heps heBudget j hj hp aP bP hab hsep width hwidth hloP hlo hhi
      mesh J hJ hmesh A hA hAupper
    have hh := actual_outerSigma_fixed_atom_W hN heta hnu heps heBudget
      j hj aP bP hsep hcut aR bR (fun i : Fin r => (J i).val) A
      inner deltaSmooth fine cell H hg.2.2
    rw [hp] at hh
    exact hh hg.1
  constructor
  · intro J hJ q
    exact (hatom J hJ).1 q
  · have hsplit := actual_outerSigma_fixed_rank_mesh_decomposition (r := r)
      hN heta hnu heps heBudget j hj aP bP mesh inner deltaSmooth fine cell H
    rw [hp] at hsplit
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro J hJ
    exact (hatom J hJ).2

end
end ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW
