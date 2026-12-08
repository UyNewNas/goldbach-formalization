import ImbalancedChen.P5OriginalWPhysicalAtomFamilyW

/-!
Acceptance evidence is recorded separately in the F086 C7 checkpoint.

F086: choose the original rough-rank bound and one mesh before N on the
same selected W row. The retained residual's original strict total cutoff
supplies its rank bound; no tuple-membership, full-Dwell or caller rank
hypothesis is substituted for the literal C6 retained support.

The resulting mesh is consumed directly by the accepted C6 fixed-rank W
identity. This does not sum over ranks, estimate the total scalar norm,
cover a prefix/policy family, remove Squarefree/retainedRoughTest, or prove
any wall, SW, PP, density or terminal estimate.
-/

namespace ImbalancedChen.P5Z.OriginalWUniformRankMesh

noncomputable section
open Classical Filter
open scoped BigOperators Topology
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
open OriginalWPhysicalAtomFamilyW ActualNormalizedPrimeLabelCoefficient

/-- Every retained residual on this original selected W row has the
original N-independent rank bound, including d = 1 and rank zero. -/
theorem selected_W_row_retained_rank_le
    {n N d : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd
        (U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy (gridBox n j) eta N))
      N (Nat.ceil
        (U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy (gridBox n j) eta N))
      ((N : ℝ) ^ (nu * epsilon ^ 2))
      (U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy (gridBox n j) eta N)) :
    d.primeFactors.card ≤ OriginalPresievedRoughRank.rankBound nu epsilon := by
  let B := gridBox n j
  let rho := nu * epsilon ^ 2
  let ell := (physicalResidual wPolicy B eta : ℝ)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy B eta N
  change d ∈ fixedRoughSupport (ordinaryRetainOdd L) N (Nat.ceil Z)
    ((N : ℝ) ^ rho) Z at hd
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := zero_lt_one.trans hn
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hpars := rational_parameters wPolicy B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta
  have hhi (i : Fin 4) : (0 : ℚ) ≤ B.hi i :=
    (gridBox_lower_positive n j i).le.trans ((gridBox_valid n j) i)
  have hT : 0 ≤ Tplus B := by
    rw [Tplus_eq_sum]
    exact Finset.sum_nonneg (fun i _ => hhi i)
  have hcap : capLower wPolicy B ≤ (153 / 256 : ℚ) := by
    simp only [capLower, wPolicy, show ¬(15 : ℕ) < 15 by omega, if_false]
    linarith [hhi 2]
  have hellQ : physicalResidual wPolicy B eta ≤ (5 / 8 : ℚ) := by
    dsimp only [physicalResidual]
    linarith [hpars.2.1, hpars.2.2.1]
  have hell : ell ≤ (5 / 8 : ℝ) := by
    change (physicalResidual wPolicy B eta : ℝ) ≤ (5 / 8 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le.mpr hellQ :
        (physicalResidual wPolicy B eta : ℝ) ≤ ((5 / 8 : ℚ) : ℝ))
  have hL : 1 < L := by
    change 1 < (N : ℝ) ^ ell
    apply Real.one_lt_rpow hn
    change (0 : ℝ) < (physicalResidual wPolicy B eta : ℝ)
    simpa only [Rat.cast_zero] using
      (Rat.cast_lt.mpr hpars.2.2.2.2.2.1 :
        ((0 : ℚ) : ℝ) < (physicalResidual wPolicy B eta : ℝ))
  have hg := canonicalSlots_original_upper_gates hL hd
  have hdL : (d : ℝ) < L := by
    have hprod : ((canonicalSlots N (Nat.ceil Z) ((N : ℝ) ^ rho) Z d).reverse.prod : ℝ)
        < L := hg.1
    simpa only [List.prod_reverse, canonicalSlots_prod hd] using hprod
  have hlo := P4ASpliceDifferenceLowerModulus.retained_pow_primeFactors_card_le
    (ordinaryRetainOdd L) N (Nat.ceil Z) (Real.rpow_nonneg hnpos.le rho) Z hd
  have hpow : (N : ℝ) ^ (rho * (d.primeFactors.card : ℝ)) ≤
      (N : ℝ) ^ (5 / 8 : ℝ) := by
    rw [Real.rpow_mul hnpos.le, Real.rpow_natCast]
    exact hlo.trans (hdL.le.trans (Real.rpow_le_rpow_of_exponent_le hn.le hell))
  have hcard := (Real.rpow_le_rpow_left_iff hn).mp hpow
  change d.primeFactors.card ≤ ⌊(5 / 8 : ℝ) / rho⌋₊
  apply (Nat.le_floor_iff (div_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) hrho.le)).mpr
  apply (le_div_iff₀ hrho).mpr
  simpa only [mul_comm] using hcard

/-- One original mesh is selected before N and works for every rank up to
the original bound. The degenerate rho = zeta mesh is retained. -/
theorem exists_selected_W_row_uniform_mesh_budget
    {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy) :
    ∃ mesh : ℕ, ∀ r : ℕ, r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
      ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
        (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
          (delta wPolicy (gridBox n j) eta : ℝ) := by
  let B := gridBox n j
  let rho := nu * epsilon ^ 2
  let zeta := (cutoffExponent wPolicy B eta : ℝ)
  let R := OriginalPresievedRoughRank.rankBound nu epsilon
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hpars := rational_parameters wPolicy B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta
  have hdelta : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast hpars.2.2.1
  have hcut : (cutoffMin n eta : ℝ) ≤ zeta := by
    have hc : (cutoffMin n eta : ℝ) ≤ (cellCutoff n eta j : ℝ) := by
      exact_mod_cast cutoffMin_le_cell eta j hj
    change (cutoffMin n eta : ℝ) ≤
      (cutoffExponent (boxPolicy (gridBox n j)) (gridBox n j) eta : ℝ) at hc
    rw [hp] at hc
    exact hc
  have he8 : epsilon ≤ 1 / 8 := heBudget.le.trans (min_le_left _ _)
  have heCut : epsilon ≤ (cutoffMin n eta : ℝ) / nu :=
    heBudget.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcutLinear := (le_div_iff₀ hnu).mp heCut
  have heSquare : epsilon ^ 2 ≤ epsilon := by nlinarith
  have hcutR : rho ≤ zeta := by
    exact (mul_le_mul_of_nonneg_left heSquare hnu.le).trans (by nlinarith [hcut])
  have hR : (0 : ℝ) < (R : ℝ) + 2 := by positivity
  have hsmall : (0 : ℝ) < (delta wPolicy B eta : ℝ) / ((R : ℝ) + 2) :=
    div_pos hdelta hR
  obtain ⟨mesh, hm⟩ := ((tendsto_logPrimeMeshStep rho zeta).eventually
    (gt_mem_nhds hsmall)).exists
  have hmeshR : ((R : ℝ) + 2) * logPrimeMeshStep rho zeta mesh ≤
      (delta wPolicy B eta : ℝ) := by
    have hmul := (lt_div_iff₀ hR).mp hm
    nlinarith
  have hstep : 0 ≤ logPrimeMeshStep rho zeta mesh := by
    unfold logPrimeMeshStep
    exact div_nonneg (sub_nonneg.mpr hcutR) (by positivity)
  refine ⟨mesh, ?_⟩
  intro r hr
  have hcast : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
  have hsum : (r : ℝ) + 2 ≤ (R : ℝ) + 2 := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hstep).trans hmeshR

/-- The original rank coverage and the literal C6 W identity share ONE
mesh fixed before N. All prefix, A and smooth parameters retain their
original conditions; the conclusion is still fixed-rank, with its exact
Squarefree/retained-rough test and original scalar factors. -/
theorem exists_actual_outerSigma_uniform_rank_mesh_W
    {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy) :
    ∃ mesh : ℕ,
      (∀ N : ℕ, 1 < N → ∀ d : ℕ,
        d ∈ fixedRoughSupport
          (ordinaryRetainOdd
            (U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy (gridBox n j) eta N))
          N (Nat.ceil
            (U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy (gridBox n j) eta N))
          ((N : ℝ) ^ (nu * epsilon ^ 2))
          (U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy (gridBox n j) eta N) →
        d.primeFactors.card ≤ OriginalPresievedRoughRank.rankBound nu epsilon) ∧
      ∀ N : ℕ, 1 < N → ∀ r : ℕ,
        r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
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
  obtain ⟨mesh, hmesh⟩ := exists_selected_W_row_uniform_mesh_budget
    heta hnu heps heBudget j hj hp
  refine ⟨mesh, ?_, ?_⟩
  · intro N hN d hd
    exact selected_W_row_retained_rank_le hN heta hnu heps j hj hp hd
  · intro N hN r hr aP bP hab hsep width hwidth hloP hlo hhi
      A hA hAupper inner deltaSmooth fine cell H
    exact actual_outerSigma_fixed_rank_mesh_W (r := r)
      hN heta hnu heps heBudget j hj hp aP bP hab hsep width hwidth hloP hlo hhi
      mesh (hmesh r hr) A hA hAupper inner deltaSmooth fine cell H

end
end ImbalancedChen.P5Z.OriginalWUniformRankMesh
