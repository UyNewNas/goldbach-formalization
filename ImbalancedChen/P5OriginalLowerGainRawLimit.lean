import ImbalancedChen.P5OriginalLowerGainFullRestoreCore

/-!
The complete original first-start / restored second-start raw density.
This file only consumes the existing ordinary-root, six-gain and restoration
limits on one finite original source policy and one root buffer rho.
It supplies no numerical integral endpoint and no prime-progression estimate.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/-- The actual two ordinary roots at the SAME fixed root buffer. -/
def lowerGainOrdinaryGrouped (rho : ℝ) : ℝ :=
  3 * ((2 * Real.exp (-Real.eulerMascheroniConstant) / (417 / 5000 : ℝ)) *
    MathlibNt.SieveTheory.suzukiContinuousLowerFactor
      (baselineCap rho / (417 / 5000 : ℝ))) +
    (2 * Real.exp (-Real.eulerMascheroniConstant) / (19 / 125 : ℝ)) *
      MathlibNt.SieveTheory.suzukiContinuousLowerFactor
        (baselineCap rho / (19 / 125 : ℝ))

/-- The already proved finite telescope, used only to join its three
increments to the already proved ordinary roots and the restored policy. -/
private theorem lowerGain_grouped_raw_eq
    (Sa Sh : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (N : ℕ) (hN : 1 < (N : ℝ)) (hrMax : rho ≤ 1 / 2500) :
    let Ta := originalLowerSourceTable Sa m e rho
    let Th := originalLowerSourceTable Sh m e rho
    let ra := retainEven (compactPlan Sa Ta rho)
      (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
    let oldH := retainEven (compactPlan Sh Th rho)
      (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) (baselineCap rho) N
    let rh := sourceBankRestoredPolicyFromTable Sh Th rho N
    3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh =
      (3 * lowerGainDensity Sa m e rho 2 N (cutoffA N) +
        lowerGainDensity Sh m e rho 2 N (cutoffH N)) +
      (3 * (actualLowerStageGain Sa m e rho (417 / 5000) 2 N +
          actualLowerStageGain Sa m e rho (417 / 5000) 3 N +
          actualLowerStageGain Sa m e rho (417 / 5000) 4 N) +
        (actualLowerStageGain Sh m e rho (19 / 125) 2 N +
          actualLowerStageGain Sh m e rho (19 / 125) 3 N +
          actualLowerStageGain Sh m e rho (19 / 125) 4 N)) +
      (rawFullStart N (cutoffH N) rh - rawFullStart N (cutoffH N) oldH) := by
  have ha := lowerGainDensity_three_four_five_ordinary Sa m e rho
    (417 / 5000) N hN (by norm_num) (by unfold baselineCap; linarith)
  have hh := lowerGainDensity_three_four_five_ordinary Sh m e rho
    (19 / 125) N hN (by norm_num) (by unfold baselineCap; linarith)
  dsimp only [cutoffA, cutoffH]
  linarith only [ha, hh]

/-- The whole original grouped raw density, including the ordinary roots,
converges on the fixed actual policy. The six gains use their original 3+1
multiplicities; restoration is added once to the second-start raw density.
All inherited source-bank gates use the caller's same rho.

No integral lower-bound assumption, free row bank, or new local N-limit is
introduced. The first-start mesh is not a premise of these fixed-policy
limits; the displayed second-start mesh is the actual restoration input. -/
theorem tendsto_originalLowerSource_grouped_raw_normalized
    (Sa Sh : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (hepos : 0 < e)
    (hmeshH : logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m <
      (e : ℝ) / 10)
    (heH : (Sh.epsilon : ℝ) ≤ 1 / 25)
    (hr : 0 < rho) (hrMax : rho ≤ 1 / 2500)
    (hhist : ∀ box ∈ sourceBank,
      m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) :
    let Ta := originalLowerSourceTable Sa m e rho
    let Th := originalLowerSourceTable Sh m e rho
    let ra := fun N => retainEven (compactPlan Sa Ta rho)
      (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
    let rh := fun N => sourceBankRestoredPolicyFromTable Sh Th rho N
    Tendsto (fun N : ℕ =>
      (3 * rawFullStart N (cutoffA N) (ra N) + rawFullStart N (cutoffH N) (rh N)) *
        Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (lowerGainOrdinaryGrouped rho +
        (3 * (lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
            lowerGainFiveIntegral Sa m e rho) +
          (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
            lowerGainFiveIntegral Sh m e rho)) +
        (∑ box ∈ sourceBank,
          ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
            restoreKernel (restoreCap box) t))) := by
  have hOrd := tendsto_lowerGainDensity_grouped_two_normalized Sa Sh m e rho hrMax
  change Tendsto _ _ (𝓝 (lowerGainOrdinaryGrouped rho)) at hOrd
  have hSix := tendsto_actualLowerStageGain_grouped_normalized Sa Sh m e rho hSa hSh hrMax
  have hRestore := tendsto_originalLowerSource_restore_at_rho
    (m := m) Sh e hepos hmeshH hSh heH rho hr hrMax hhist
  dsimp only at hRestore ⊢
  apply ((hOrd.add hSix).add hRestore).congr'
  have hN : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      2 ≤ N := (eventually_ge_atTop 2).filter_mono inf_le_left
  filter_upwards [hN] with N hN
  have heq := lowerGain_grouped_raw_eq Sa Sh m e rho N
    (by exact_mod_cast (show 1 < N by omega)) hrMax
  dsimp only at heq
  rw [heq]
  ring

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
