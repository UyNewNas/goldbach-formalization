import ImbalancedChen.P5OriginalLowerSourceRestoreCore
import ImbalancedChen.P5OriginalSourceBankCertifiedGain

/-! Numerical-certificate consumer; the analytic declarations retain their
original names in the imported Core module. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators Topology
open Filter Topology MeasureTheory
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2PhysicalIncomingPrefixCells
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

theorem exists_originalLowerSource_certified_raw_gain
    {m : ℕ} (S : CompactStart) (e : ℚ) (hepos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (hS : S.start = .second)
    (he : (S.epsilon : ℝ) ≤ 1 / 25) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
      ∀ margin : ℝ, 0 < margin →
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
            singularSeries N / Real.log (N : ℝ) ≤
          rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) := by
  obtain ⟨rho, hr, hrMax, hlimit⟩ := tendsto_originalLowerSource_restore (m:=m) S e hepos hmesh hS he
  let old := fun N : ℕ =>
    retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let integral : ℝ := ∑ box ∈ sourceBank,
    ∫ t in m800Region box (qA0 box) (qA1 box), restoreKernel (restoreCap box) t
  change Tendsto (fun N : ℕ =>
    (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
      rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
    (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 integral) at hlimit
  have hcert : (5900940623085383187303 : ℝ) / 2 ^ 80 ≤ integral :=
    sourceRestoreIntegral_bound
  refine ⟨rho, hr, hrMax, ?_⟩
  intro margin hmargin
  have hnear : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (5900940623085383187303 : ℝ) / 2 ^ 80 - margin <
        (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
          rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N :=
    (tendsto_order.mp hlimit).1 _ ((sub_lt_self _ hmargin).trans_le hcert)
  rw [Filter.eventually_inf_principal] at hnear
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnear
  refine ⟨max N1 2, le_max_right _ _, ?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hbound := (hN1 N ((le_max_left _ _).trans hN) ⟨hNpos, hEven⟩).le
  have hscaled := (le_div_iff₀ (singularSeries_pos N)).mp hbound
  have hraw := (div_le_iff₀ hlog).mpr hscaled
  change rawFullStart N (cutoffH N) (old N) +
    ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
      singularSeries N / Real.log (N : ℝ) ≤
    rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N)
  linarith only [hraw]


theorem exists_originalLowerSource_certified_physical_density
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (e : ℚ),
        0 < e → logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10 →
        S.start = .second → (S.epsilon : ℝ) ≤ 1 / 25 →
        ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
        ∀ tauMax : ℝ, 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        let policy := sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, hphysical⟩ :=
    exists_sourceBank_restored_physical_density_minorant_of_table (delta / 2) epsilonMax
      (half_pos hd) hepsilonMax
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro m S e hepos hmesh hS hepsilon
  obtain ⟨rho, hr, hrMax, hgain⟩ :=
    exists_originalLowerSource_certified_raw_gain (m:=m) S e hepos hmesh hS hepsilon
  obtain ⟨Ng, hNg, hgainN⟩ := hgain (delta / 2) (half_pos hd)
  refine ⟨rho, hr, hrMax, ?_⟩
  intro tauMax htauMax
  obtain ⟨tau, ht, htMax, htLevel, Np, _hNp, hphysicalN⟩ :=
    hphysical m S (originalLowerSourceTable S m e rho) rho tauMax hr.le hrMax htauMax
  refine ⟨tau, ht, htMax, htLevel, max Ng Np, hNg.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNg' : Ng ≤ N := (le_max_left _ _).trans hN
  have hNp' : Np ≤ N := (le_max_right _ _).trans hN
  have hraw := hgainN N hNg' hEven
  obtain ⟨hminorant, hunit, hdensity, hlevel⟩ := hphysicalN N hNp' hEven
  dsimp only at hraw hdensity ⊢
  refine ⟨hminorant, hunit, ?_, hlevel⟩
  let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  calc
    rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
          singularSeries N / Real.log (N : ℝ) =
      (rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta / 2) *
          singularSeries N / Real.log (N : ℝ)) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
    _ ≤ rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := sub_le_sub_right hraw _
    _ ≤ _ := hdensity


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
