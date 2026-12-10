import ImbalancedChen.P5OriginalWDyadicNumericGates

/-!
F086 / SOURCE ONLY / UNCOMPILED / ZERO NEW FORMAL CREDIT.
Parent: 1b29f11dfbad96d3e2e5609f3b24dc70b6c60595.
Frozen coefficient-appendix.tex, medium checks: complete scale and residue.
Reuse accepted actual W dyadic numeric theorem. Same mesh, family, original
coefficients, signs, and all four numeric gates. Enlarge only the eventual
threshold; derive U >= 1, V=x/U >= 1, U*V=x and exp(exp 1)<x.
No MediumAtom, alpha/beta, SW, PP, density, or analytic closure asserted.
-/
namespace ImbalancedChen.P5Z.OriginalWCompleteScale

noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalNearCapRealEndpointGeometry
open OriginalOrdinaryCommonBetaModel OriginalPresievedRoughPrimeSlots
open OriginalPresievedOuterAtomCoefficient OriginalWActualSmoothWeight
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWRetainedRoughSelector
open OriginalWUniformRankMesh ActualNormalizedPrimeLabelCoefficient

open PresievedRoughSlotAffineGates

open UniqueHalfOpenDyadicFactors (indices length length_one_le numeric_downward)

private theorem large_scale_of_residue_bound {N : ℕ} {x kappa : ℝ}
    (hk : 0 < kappa) (hx : 1 < x)
    (hNx : (N : ℝ) ≤ x ^ (1 + kappa))
    (hcN : Nat.ceil ((Real.exp (Real.exp 1)) ^ (1 + kappa)) < N) :
    Real.exp (Real.exp 1) < x := by
  let L := Real.exp (Real.exp 1)
  have hcast : ((Nat.ceil (L ^ (1 + kappa)) : ℕ) : ℝ) < (N : ℝ) := by
    exact_mod_cast hcN
  by_contra hn
  have hxl : x ≤ L := le_of_not_gt hn
  have hp : x ^ (1 + kappa) ≤ L ^ (1 + kappa) :=
    Real.rpow_le_rpow (zero_lt_one.trans hx).le hxl (by linarith)
  have hceil : L ^ (1 + kappa) ≤ (Nat.ceil (L ^ (1 + kappa)) : ℝ) := Nat.le_ceil _
  exact (not_lt_of_ge ((hNx.trans hp).trans hceil)) hcast

private theorem complete_length_fields {x U z : ℝ}
    (hx : 1 < x) (hz : 0 < z) (hzhi : z ≤ 1 / 128)
    (hUlo : x ^ (2 * z) ≤ U)
    (hUhi : U ≤ x ^ (1 / 3 + z / 2)) :
    1 ≤ U ∧ 1 ≤ x / U ∧ U * (x / U) = x := by
  have hU1 : 1 ≤ U :=
    (Real.one_le_rpow hx.le (by linarith)).trans hUlo
  have hUp : 0 < U := zero_lt_one.trans_le hU1
  have hUx : U ≤ x := by
    calc
      U ≤ x ^ (1 / 3 + z / 2) := hUhi
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = x := Real.rpow_one x
  have hV : 1 ≤ x / U := by
    apply (le_div_iff₀ hUp).2
    simpa only [one_mul] using hUx
  have hscale : U * (x / U) = x := by
    field_simp [hUp.ne']
  exact ⟨hU1, hV, hscale⟩

theorem exists_actual_outerSigma_all_rank_mesh_W_with_complete_scale
    {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy) :
    ∃ mesh : ℕ,
      (∀ r : ℕ, r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
        ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
          (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
            (delta wPolicy (gridBox n j) eta : ℝ)) ∧
      (∀ {c C kappa kappa0 : ℝ}, 0 < c → 0 < C →
        0 < kappa → kappa ≤ U1011OriginalFifteenMediumNumericGates.sigma n eta / 200 →
        0 < kappa0 → kappa0 < kappa / (4 * (1 + kappa)) →
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ x : ℝ,
          c * (N : ℝ) ^ (1 - kappa0) ≤ x → x ≤ C * N →
          1 < x ∧ Real.exp (Real.exp 1) < x ∧ C⁻¹ * x ≤ N ∧ (N : ℝ) ≤ x ^ (1 + kappa) ∧
          ∀ U : ℝ,
            x ^ (2 * U1011OriginalFifteenMediumNumericGates.zeta n eta) ≤ U →
            U ≤ x ^ (1 / 3 + U1011OriginalFifteenMediumNumericGates.zeta n eta / 2) →
          let A := U1011OriginalFifteenMediumNumericGates.innerQuery x U
            (U1011OriginalFifteenMediumNumericGates.zeta n eta)
          1 ≤ A ∧ A ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
          1 ≤ U ∧ 1 ≤ x / U ∧ U * (x / U) = x ∧
          ∀ aP bP : Fin 4 → ℝ, (∀ i, aP i ≤ bP i) →
            (∀ i : Fin 3, bP i.succ ≤ aP i.castSucc) →
          ∀ width : ℝ, width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2 →
            (∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i) →
            (∀ i, ((gridBox n j).lo i : ℝ) ≤ bP i) →
            (∀ i, bP i ≤ ((gridBox n j).hi i : ℝ) +
              endpointPadding wPolicy (gridBox n j) eta) →
          ∀ r : ℕ, r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
          ∀ J ∈ PresievedRoughGateMeshReserve.outerCells r (nu * epsilon ^ 2)
            (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
            (physicalResidual wPolicy (gridBox n j) eta : ℝ) mesh,
          let v := fun i : Fin r => logPrimeMeshPoint (nu * epsilon ^ 2)
            (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ((J i).val + 1)
          let abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
            N (gridBox n j) eta bP v A (nu * epsilon)
          1 ≤ abc.1 ∧ 1 ≤ abc.2.1 ∧ 1 ≤ abc.2.2 ∧
            U1011OriginalFifteenMediumNumericGates.NumericGates
              N x U abc.1 abc.2.1 abc.2.2
              (U1011OriginalFifteenMediumNumericGates.sigma n eta) ∧
          ∀ k1 ∈ indices abc.1, ∀ k2 ∈ indices abc.2.1, ∀ k3 ∈ indices abc.2.2,
            U1011OriginalFifteenMediumNumericGates.NumericGates
              N x U (length k1) (length k2) (length k3)
              (U1011OriginalFifteenMediumNumericGates.sigma n eta)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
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
  obtain ⟨mesh, hmesh, hnumeric, hfamily⟩ :=
    OriginalWDyadicNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_dyadic_numeric_gates
      heta hnu heps heBudget j hj hp
  refine ⟨mesh, hmesh, ?_, hfamily⟩
  intro c C kappa kappa0 hc hC hk0 hk ht0 ht
  obtain ⟨N0, hN0, hthreshold⟩ := hnumeric hc hC hk0 hk ht0 ht
  let L : ℝ := Real.exp (Real.exp 1)
  let T : ℕ := Nat.ceil (L ^ (1 + kappa)) + 1
  refine ⟨max N0 T, hN0.trans (le_max_left _ _), ?_⟩
  intro N hNN x hlow hupp
  obtain ⟨hx, hxN, hNx, hquery⟩ :=
    hthreshold N ((le_max_left _ _).trans hNN) x hlow hupp
  have hT : T ≤ N := (le_max_right _ _).trans hNN
  have hcN : Nat.ceil (L ^ (1 + kappa)) < N := Nat.lt_of_succ_le hT
  have hlarge : L < x := large_scale_of_residue_bound hk0 hx hNx hcN
  refine ⟨hx, hlarge, hxN, hNx, ?_⟩
  intro U hUlo hUhi
  obtain ⟨hAlo, hAhi, hendpoints⟩ := hquery U hUlo hUhi
  obtain ⟨hz, hzhi, _, _⟩ :=
    U1011OriginalFifteenMediumNumericGates.analytic_choice_bounds n eta heta
  obtain ⟨hU1, hV, hscale⟩ := complete_length_fields hx hz hzhi hUlo hUhi
  exact ⟨hAlo, hAhi, hU1, hV, hscale, hendpoints⟩

end
end ImbalancedChen.P5Z.OriginalWCompleteScale
