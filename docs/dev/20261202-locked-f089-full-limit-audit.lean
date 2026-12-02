import ImbalancedChen.P5OriginalLowerGainFullRestore

open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

example (S : CompactStart) :
    IntegrableOn (lowerGainIdealThreeKernel S) (lowerGainPositiveBox S 3) := by
  exact integrableOn_lowerGainIdealThreeKernel S

example (S : CompactStart) :
    IntegrableOn (lowerGainIdealFourKernel S) (lowerGainPositiveBox S 4) := by
  exact integrableOn_lowerGainIdealFourKernel S

example (S : CompactStart) :
    IntegrableOn (lowerGainIdealFiveKernel S) (lowerGainPositiveBox S 5) := by
  exact integrableOn_lowerGainIdealFiveKernel S

example (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealThreeIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullThreeIntegral S)) := by
  exact tendsto_lowerGainIdealThreeIntegral_cutoff S

example (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealFourIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullFourIntegral S)) := by
  exact tendsto_lowerGainIdealFourIntegral_cutoff S

example (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealFiveIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullFiveIntegral S)) := by
  exact tendsto_lowerGainIdealFiveIntegral_cutoff S

example
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (rhoMax : ℝ) (hRhoMax : 0 < rhoMax)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = Sa.start ∧ Th.start = Sh.start ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧ rho ≤ rhoMax ∧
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
      Tendsto (fun N : ℕ =>
        (3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
            (actualLowerStageGain Th m e rho (19 / 125) 2 N +
              actualLowerStageGain Th m e rho (19 / 125) 3 N +
              actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
          Real.log (N : ℝ) / singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
        (𝓝 (3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
                  lowerGainFiveIntegral Ta m e rho) +
                (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
                  lowerGainFiveIntegral Th m e rho))) := by
  exact exists_originalLowerGain_common_full_limit Sa Sh hSa hSh rhoMax hRhoMax eta heta

example {rho rhoH : ℝ} (hle : rho ≤ rhoH)
    (hhistH : ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rhoH) :
    ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho := by
  exact sourceBank_history_of_le hle hhistH

example {m : ℕ} (S : CompactStart)
    (e : ℚ) (hepos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (hS : S.start = .second) (he : (S.epsilon : ℝ) ≤ 1/25)
    (rho : ℝ) (hr : 0 < rho) (hrMax : rho ≤ 1/2500)
    (hhist : ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho) :
    let T := originalLowerSourceTable S m e rho
    let old := fun N => retainEven (compactPlan S T rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S T rho N) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
        restoreKernel (restoreCap box) t)) := by
  exact tendsto_originalLowerSource_restore_at_rho (m := m) S e hepos hmesh hS he rho hr hrMax hhist

example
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
  exact exists_originalLowerGain_common_full_restore Sa Sh hSa hSh eta heta

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.integrableOn_lowerGainIdealThreeKernel
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.integrableOn_lowerGainIdealFourKernel
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.integrableOn_lowerGainIdealFiveKernel
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealThreeIntegral_cutoff
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealFourIntegral_cutoff
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealFiveIntegral_cutoff
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_full_limit
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.sourceBank_history_of_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_restore_at_rho
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_full_restore

/- Direct type and proof dependencies are recorded separately.
The commands above audit the transitive assumption boundary. -/
run_cmd do
  let env ← Lean.getEnv
  for n in #[``ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_full_restore,
      ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_full_limit,
      ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_restore_at_rho,
      ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealThreeIntegral_cutoff,
      ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealFourIntegral_cutoff,
      ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainIdealFiveIntegral_cutoff] do
    let some ci := env.find? n | throwError "Missing audited declaration: {n}"
    Lean.logInfo m!"TYPE_CONSTANTS {n}: {ci.type.getUsedConstants}"
    let some v := ci.value? (allowOpaque := true) | throwError "Missing proof value: {n}"
    Lean.logInfo m!"PROOF_CONSTANTS {n}: {v.getUsedConstants}"
