import ImbalancedChen.P5OriginalWScalarNorm
import ImbalancedChen.P5OriginalWWholeAtomGeometry
import ImbalancedChen.P5OriginalWWholeAtomMediumGates

/-!
F086: the original W atom family and strict numeric gates on one mesh.

The accepted original mesh supplier chooses the witness once before N.
The same witness carries the unchanged all-rank identity, total scalar
norm, and original geometric budget. Actual outer-cell geometry supplies
the existing whole-W Medium numeric theorem at its original inner query.
Only the missing witness and endpoint information is connected here.

The full original x/U windows and beta exponent nu * epsilon are retained.
The four strict gates are reused, not reproved. This theorem supplies no
analytic estimate, logarithmic chart payment or formula-root closure.
-/

namespace ImbalancedChen.P5Z.OriginalWMeshNumericGates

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

open private actual_W_scalar_abs_le from ImbalancedChen.P5OriginalWScalarNorm

private theorem actual_W_outer_mesh_numeric_geometry
    {n N r : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n)
    (hp : boxPolicy (gridBox n j) = wPolicy)
    (aP bP : LogFour) (hab : ∀ i, aP i ≤ bP i)
    (width : ℝ)
    (hwidth : width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2)
    (hloP : ∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i)
    (mesh : ℕ) (J : PresievedRoughGateMeshReserve.Grid r mesh)
    (houter : J ∈ PresievedRoughGateMeshReserve.outerCells r
      (nu * epsilon ^ 2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
      (physicalResidual wPolicy (gridBox n j) eta : ℝ) mesh) :
    let z := (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
    let v := fun i : Fin r =>
      logPrimeMeshPoint (nu * epsilon ^ 2) z mesh ((J i).val + 1)
    let roughWidth := ((r : ℝ) + 2) *
      logPrimeMeshStep (nu * epsilon ^ 2) z mesh
    (∀ i, 0 ≤ v i) ∧ Antitone v ∧ (∀ i, v i ≤ bP 2) ∧
      (∀ i, Even i.val → cube v i <
        (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth) := by
  dsimp only
  let B := gridBox n j
  let z := (cutoffExponent wPolicy B eta : ℝ)
  let v := fun i : Fin r =>
    logPrimeMeshPoint (nu * epsilon ^ 2) z mesh ((J i).val + 1)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hpars := rational_parameters wPolicy B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta
  have hxi : (0 : ℝ) < (xi wPolicy B eta : ℝ) := by
    exact_mod_cast hpars.2.2.2.1
  have hzle : z ≤ (B.lo 3 : ℝ) - (xi wPolicy B eta : ℝ) := by
    dsimp [z, cutoffExponent]
    exact_mod_cast min_le_left (B.lo 3 - xi wPolicy B eta)
      (physicalResidual wPolicy B eta / (2 + rho wPolicy B eta))
  have hzupper : z ≤ bP 2 := by
    have hh := hloP 2
    have hw := hwidth
    change width ≤ (xi wPolicy B eta : ℝ) / 2 at hw
    linarith [hab 2]
  have hcommon := OriginalPresievedOuterAtomArithmetic.common_parameters_on_selected_cell
    hN hnu heps heBudget j hj
  rw [hp] at hcommon
  have hzlow : nu * epsilon ^ 2 ≤ z := by
    have hwZ := hcommon.1
    change (N : ℝ) ^ (nu * epsilon ^ 2) ≤ (N : ℝ) ^ z at hwZ
    by_contra! h
    exact (not_lt_of_ge hwZ) (Real.rpow_lt_rpow_of_exponent_lt hn h)
  have hstep : 0 ≤ logPrimeMeshStep (nu * epsilon ^ 2) z mesh :=
    div_nonneg (sub_nonneg.mpr hzlow) (by positivity)
  have hm := logPrimeMeshPoint_mono hzlow mesh
  have hvz (i : Fin r) : v i ≤ z := by
    change logPrimeMeshPoint (nu * epsilon ^ 2) z mesh ((J i).val + 1) ≤ z
    simpa only [logPrimeMeshPoint_last] using hm (Nat.succ_le_of_lt (J i).isLt)
  have hv0 (i : Fin r) : 0 ≤ v i := by
    have hh : nu * epsilon ^ 2 ≤ v i := by
      simpa only [logPrimeMeshPoint_zero] using hm (Nat.zero_le ((J i).val + 1))
    exact (by positivity : 0 ≤ nu * epsilon ^ 2).trans hh
  obtain ⟨x, hx, hxreg⟩ := (Finset.mem_filter.mp houter).2
  have hreg := (PresievedRoughGateMeshReserve.roughRegion_dictionary _ x).mp hxreg
  have hxcell := mem_logPrimeMeshCell.mp hx
  have hvanti : Antitone v := by
    intro i k hik
    apply hm
    suffices (J k).val ≤ (J i).val by omega
    by_contra! hbad
    have hik' : i < k := lt_of_le_of_ne hik (by intro he; subst k; omega)
    have hmid := hm (show (J i).val + 1 ≤ (J k).val by omega)
    have hlt := (hxcell i).2.trans_le (hmid.trans (hxcell k).1)
    exact (not_lt_of_ge (hreg.2 hik').le) hlt
  let step := logPrimeMeshStep (nu * epsilon ^ 2) z mesh
  let roughWidth := ((r : ℝ) + 2) * step
  have hvx (i : Fin r) : v i ≤ x i + step := by
    change logPrimeMeshHi (nu * epsilon ^ 2) z mesh J i ≤ x i + step
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_left (hxcell i).1 _
  have hcubes (i : Fin r) (he : Even i.val) :
      cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth := by
    let S := Finset.univ.filter (fun k : Fin r => k.val < i.val)
    have hS : S ⊆ Finset.univ.erase i := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      subst k
      exact (lt_irrefl i.val) (Finset.mem_filter.mp hk).2
    have hcard : S.card + 1 ≤ r := by
      have hh := Finset.card_le_card hS
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hh
      have hir := i.isLt
      omega
    have hsum : (∑ k ∈ S, v k) ≤ (∑ k ∈ S, x k) + (S.card : ℝ) * step := by
      calc
        _ ≤ ∑ k ∈ S, (x k + step) := Finset.sum_le_sum (fun k _ => hvx k)
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hc : (S.card : ℝ) + 1 ≤ r := by exact_mod_cast hcard
    have hpaid := mul_le_mul_of_nonneg_right hc hstep
    have hxgate := hreg.1.2 i he
    change (∑ k ∈ S, x k) + 3 * x i < (physicalResidual wPolicy B eta : ℝ) at hxgate
    change (∑ k ∈ S, v k) + 3 * v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth
    dsimp [roughWidth]
    nlinarith [hvx i]
  exact ⟨hv0, hvanti, fun i => (hvz i).trans hzupper, hcubes⟩


/-- One mesh, selected before N, carries the original complete W family,
its scalar norm, and the original strict numeric gates at the same
actual atom endpoints and legal inner query. -/
theorem exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates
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
          1 < x ∧ C⁻¹ * x ≤ N ∧ (N : ℝ) ≤ x ^ (1 + kappa) ∧
          ∀ U : ℝ,
            x ^ (2 * U1011OriginalFifteenMediumNumericGates.zeta n eta) ≤ U →
            U ≤ x ^ (1 / 3 + U1011OriginalFifteenMediumNumericGates.zeta n eta / 2) →
          let A := U1011OriginalFifteenMediumNumericGates.innerQuery x U
            (U1011OriginalFifteenMediumNumericGates.zeta n eta)
          1 ≤ A ∧ A ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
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
  obtain ⟨mesh, hmesh⟩ := exists_selected_W_row_uniform_mesh_budget
    heta hnu heps heBudget j hj hp
  let R := OriginalPresievedRoughRank.rankBound nu epsilon
  let atoms := fun r => PresievedRoughGateMeshReserve.outerCells r
    (nu * epsilon ^ 2) (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
    (physicalResidual wPolicy (gridBox n j) eta : ℝ) mesh
  let C : ℝ := ∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r,
    (((r + 4).factorial : ℕ) : ℝ) ^ 3
  refine ⟨mesh, hmesh, ?_, C, ?_, ?_⟩
  · intro c C kappa kappa0 hc hC hk0 hk ht0 ht
    obtain ⟨Nw, hNw, hwhole⟩ :=
      OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
        n eta heta nu epsilon hnu heps heBudget hc hC hk0 hk ht0 ht
    obtain ⟨Nq, _hNq, hquery⟩ :=
      U1011OriginalFifteenMediumNumericGates.exists_original15_medium_numeric_threshold
        n eta heta hc hC hk0 hk ht0 ht
    refine ⟨max Nw Nq, hNw.trans (le_max_left _ _), ?_⟩
    intro N hNN x hlow hupp
    have hNw' : Nw ≤ N := (le_max_left _ _).trans hNN
    have hNq' : Nq ≤ N := (le_max_right _ _).trans hNN
    have hN : 1 < N := lt_of_lt_of_le (by omega : 1 < Nw) hNw'
    obtain ⟨hx, hxN, hNx, hnum⟩ := hwhole N hNw' x hlow hupp
    have hqueryU := (hquery N hNq' x hlow hupp).2.2.2
    refine ⟨hx, hxN, hNx, ?_⟩
    intro U hUlo hUhi
    have hA := hqueryU U hUlo hUhi
    refine ⟨hA.1, hA.2.1, ?_⟩
    intro aP bP hab hsep width hwidth hloP hlo hhi r hr J hJ
    obtain ⟨hv0, hvanti, hvlate, hcubes⟩ := actual_W_outer_mesh_numeric_geometry
      hN heta hnu heps heBudget j hj hp aP bP hab width hwidth hloP mesh J hJ
    have hu2 : 0 ≤ bP 2 := by
      have hh : (0 : ℝ) < ((gridBox n j).lo 2 : ℝ) := by
        exact_mod_cast gridBox_lower_positive n j 2
      exact hh.le.trans (hlo 2)
    have hu10 : bP 1 ≤ bP 0 := (hsep (0 : Fin 3)).trans (hab 0)
    have hu32 : bP 3 ≤ bP 2 := (hsep (2 : Fin 3)).trans (hab 2)
    exact hnum U hUlo hUhi j hj hp bP hlo hhi hu2 hu10 hu32
      (fun i => logPrimeMeshPoint (nu * epsilon ^ 2)
        (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ((J i).val + 1))
      hv0 hvanti hvlate
      (((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
        (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh)
      (hmesh r hr) hcubes
  · exact Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  · intro N hN aP bP hab hsep width hwidth hloP hlo hhi
      A hA hAupper inner deltaSmooth fine cell H
    have hfixed (r : ℕ) (hr : r ≤ R) :=
      OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W (r := r)
        hN heta hnu heps heBudget j hj hp aP bP hab hsep width hwidth hloP hlo hhi
        mesh (hmesh r hr) A hA hAupper inner deltaSmooth fine cell H
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      exact (hfixed r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).1
    · let B := gridBox n j
      let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
      let L := U1011OriginalSixteenJointNearCapCompiler.rowD wPolicy B eta N
      let cap := Nat.ceil Z
      let w := (N : ℝ) ^ (nu * epsilon ^ 2)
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
            (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le
              (selected_W_row_retained_rank_le hN heta hnu heps j hj hp hd)))
            (term e ts)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r hr
          exact (hfixed r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).2
    · apply Finset.sum_le_sum
      intro r _hr
      apply Finset.sum_le_sum
      intro J _hJ
      exact actual_W_scalar_abs_le N (gridBox n j) eta bP
        (fun i => logPrimeMeshPoint (nu * epsilon ^ 2)
          (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ((J i).val + 1))
        A (fun i => (J i).val)

end
end ImbalancedChen.P5Z.OriginalWMeshNumericGates
