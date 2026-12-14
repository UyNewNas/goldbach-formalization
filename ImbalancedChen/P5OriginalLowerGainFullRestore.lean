import ImbalancedChen.P5OriginalLowerGainFullRestoreCore
import ImbalancedChen.P5OriginalLowerSourceRestore

/-! Numerical-certificate consumer; the analytic declarations retain their
original names in the imported Core module. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology

/- F089 terminal composition: restore on the caller's SAME rho.
   Reuses the existing original source-bank restoration supplier.
   No new source rows, cap definitions, numerical certificates, or N-limit
   argument: the proof below is the original finite-sum consumer with
   its existential rho selection replaced by the caller's rho/history. -/

open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/- F089 terminal composition for the SAME actual finite policy.
   No new row bank, integral approximation, or arithmetic limit proof. -/

open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/-- The six full-history integrals and the original certified source-bank
restoration share one positive cutoff, mesh, buffer, and rho. The source
history witness is chosen first and used as the common supplier's rho
ceiling. The returned arithmetic limit is the sum of the accepted six
ordinary gains and restoration of that exact second-start policy. -/
theorem exists_originalLowerGain_common_full_restore
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = Sa.start ∧ Th.start = Sh.start ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      |(3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
              lowerGainFiveIntegral Ta m e rho) +
            (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
              lowerGainFiveIntegral Th m e rho)) -
        (3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
              lowerGainFullFiveIntegral Sa) +
            (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
              lowerGainFullFiveIntegral Sh))| < eta ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho) ∧
      (let T := originalLowerSourceTable Th m e rho
       let old := fun N => retainEven (compactPlan Th T rho)
         (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) (baselineCap rho) N
       Tendsto (fun N : ℕ =>
         (3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
               actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
               actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
             (actualLowerStageGain Th m e rho (19 / 125) 2 N +
               actualLowerStageGain Th m e rho (19 / 125) 3 N +
               actualLowerStageGain Th m e rho (19 / 125) 4 N) +
             (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable Th T rho N) -
               rawFullStart N (cutoffH N) (old N))) *
           Real.log (N : ℝ) / singularSeries N)
         (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
         (𝓝 ((3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
                   lowerGainFiveIntegral Ta m e rho) +
                 (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
                   lowerGainFiveIntegral Th m e rho)) +
               (∑ box ∈ sourceBank,
                 ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
                   restoreKernel (restoreCap box) t)))) ∧
      (5900940623085383187303 : ℝ) / 2 ^ 80 ≤
        ∑ box ∈ sourceBank,
          ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
            restoreKernel (restoreCap box) t := by
  obtain ⟨rhoH, hRhoH, _hRhoHMax, hhistH⟩ := sourceBank_common_history
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, hepsEq, hepsA, hepsH,
      he, hrho, hrhoMax, hrhoH, hma, hmh, happrox, hN⟩ :=
    exists_originalLowerGain_common_full_limit Sa Sh hSa hSh rhoH hRhoH eta heta
  have hhist := sourceBank_history_of_le hrhoH hhistH
  have heps25 : (Th.epsilon : ℝ) ≤ 1 / 25 :=
    hepsH.trans (by norm_num)
  have hRestore := tendsto_originalLowerSource_restore_at_rho
    (m := m) Th e he hmh (hTh.trans hSh) heps25 rho hrho hrhoMax hhist
  refine ⟨Ta, Th, m, e, rho, hTa, hTh, hepsEq, hepsA, hepsH,
    he, hrho, hrhoMax, hma, hmh, happrox, hhist, ?_, sourceRestoreIntegral_bound⟩
  dsimp only
  apply (hN.add hRestore).congr'
  apply Filter.Eventually.of_forall
  intro N
  dsimp only
  ring

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
