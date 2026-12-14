import ImbalancedChen.P5OriginalLowerGainBaselineCore
import ImbalancedChen.F075V4RawRev1
import ImbalancedChen.F075V4RawWeightedOddCells
import ImbalancedChen.F075V4RawLogTailScalar
import ImbalancedChen.F075V4RawRestoreDisjoint
import ImbalancedChen.F075V4RestoreGateReserve

/-!
F075.raw / raw.rev2 (V4) source candidate.
Retain the ordinary-root reserve, grouped six-integral approximation,
and normalized six-gain limit on the SAME original coarse tables and
restoration buffer before selecting any physical beta or rounding mesh.
This reuses the existing raw limit and the common six-integral cutoff
consumer and the finite continuous odd-source approximation on the same
actual coarse tables. The common N threshold covers both the raw lower bound
and the finite-source comparison. Strict compilation and replay are pending.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory

theorem exists_f075_raw_common_history_witness
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta : ℝ) (hd : 0 < delta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      F075RestoreSeparation Th m e rho ∧
      (∃ d : ℝ, 0 < d ∧ F075RestoreGateReserve rho d) ∧
      |lowerGainOrdinaryGrouped rho - lowerGainOrdinaryGrouped 0| < delta / 4 ∧
      |(3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
              lowerGainFiveIntegral Ta m e rho) +
            (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
              lowerGainFiveIntegral Th m e rho)) -
        lowerGainFullGrouped Sa Sh| < delta / 4 ∧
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
                  lowerGainFiveIntegral Th m e rho))) ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        (3 * f075HistoricalMissMass Ta m rho N + f075HistoricalMissMass Th m rho N < delta / 4) ∧
        (∀ d : ℕ, d0 ≤ d →
          |(3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
                  actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
                  actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
                (actualLowerStageGain Th m e rho (19 / 125) 2 N +
                  actualLowerStageGain Th m e rho (19 / 125) 3 N +
                  actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
              Real.log (N : ℝ) / singularSeries N -
            f075FiniteMixedSixGain Ta Th m e rho d N| < delta / 4) ∧
        let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
          (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
        let rh := sourceBankRestoredPolicyFromTable Th
          (originalLowerSourceTable Th m e rho) rho N
        (lowerGainFullRestoredBaseline Sa Sh - delta) *
          singularSeries N / Real.log (N : ℝ) ≤
            3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh := by
  have hd4 : 0 < delta / 4 := by linarith
  obtain ⟨r, hr, hclose⟩ :=
    Metric.continuousAt_iff.mp continuousAt_lowerGainOrdinaryGrouped_zero (delta / 4) hd4
  obtain ⟨rhoH, hRhoH, _hRhoHMax, hhistH⟩ := sourceBank_common_history
  have hcap : 0 < min (rhoH / 2) (r / 2) := lt_min (half_pos hRhoH) (half_pos hr)
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
      he, hrho, hrhoMax, hrhoCap, hma, hmh, hwall, happrox, hSixN⟩ :=
    exists_f075_common_full_limit_with_wall Sa Sh hSa hSh
      (min (rhoH / 2) (r / 2)) hcap (delta / 4) (delta / 4) hd4 hd4
  have hTa' := hTa.trans hSa
  have hTh' := hTh.trans hSh
  have hstrict : rho < rhoH :=
    (hrhoCap.trans (min_le_left _ _)).trans_lt (by linarith only [hRhoH])
  have hhist := sourceBank_history_of_le hstrict.le hhistH
  have hreserve := exists_f075_restore_gate_reserve rho rhoH hstrict hhistH
  have hdist : dist rho 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrho]
    have hle := hrhoCap.trans (min_le_right _ _)
    linarith
  have hOrd : |lowerGainOrdinaryGrouped rho - lowerGainOrdinaryGrouped 0| < delta / 4 := by
    simpa only [Real.dist_eq] using hclose hdist
  have hlim := tendsto_originalLowerSource_grouped_raw_normalized
    Ta Th m e rho hTa' hTh' he hmh (heh.trans (by norm_num)) hrho hrhoMax hhist
  let finiteGain :=
    3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
      lowerGainFiveIntegral Ta m e rho) +
      (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
        lowerGainFiveIntegral Th m e rho)
  let restore := ∑ box ∈ sourceBank,
    ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ), restoreKernel (restoreCap box) t
  have hvalue : lowerGainFullRestoredBaseline Sa Sh - delta <
      lowerGainOrdinaryGrouped rho + finiteGain + restore := by
    change |finiteGain - lowerGainFullGrouped Sa Sh| < delta / 4 at happrox
    have h1 := (abs_lt.mp hOrd).1
    have h2 := (abs_lt.mp happrox).1
    unfold lowerGainFullRestoredBaseline
    change lowerGainOrdinaryGrouped 0 + lowerGainFullGrouped Sa Sh + restore - delta < _
    linarith
  dsimp only at hlim
  have hnear := (tendsto_order.mp hlim).1
    (lowerGainFullRestoredBaseline Sa Sh - delta) hvalue
  rw [Filter.eventually_inf_principal] at hnear
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnear
  obtain ⟨d0, hd0, Nd, hNd, hfinite⟩ :=
    exists_f075_grouped_mixed_six_finite_source_threshold Ta Th m e rho
      (delta / 4) hTa' hTh' hrhoMax hd4
  obtain ⟨Nwall, hNwall, hwallN⟩ := hwall
  refine ⟨Ta, Th, m, e, rho, hTa', hTh', heps, hea, heh,
    he, hrho, hrhoMax, hma, hmh, hhist,
    f075_raw_rev2_restore_separation Th m e he rho hrho.le hmh,
    hreserve, hOrd, ?_, hSixN,
    d0, hd0, max (max N1 Nd) Nwall, hNwall.trans (le_max_right _ _), ?_⟩
  · change |finiteGain - lowerGainFullGrouped Sa Sh| < delta / 4
    exact happrox
  ·
    intro N hN hEven
    have hNdN : Nd ≤ N := (le_max_right N1 Nd).trans ((le_max_left _ _).trans hN)
    refine ⟨hwallN N ((le_max_right _ _).trans hN), fun d hd => hfinite d N hd hNdN hEven, ?_⟩
    have hN2 : 2 ≤ N := hNd.trans hNdN
    have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlog := Real.log_pos hNreal
    have hb := (hN1 N ((le_max_left N1 Nd).trans ((le_max_left _ _).trans hN)) ⟨by omega, hEven⟩).le
    have hs := (le_div_iff₀ (singularSeries_pos N)).mp hb
    exact (div_le_iff₀ hlog).mpr hs


/-- The raw common-history consumer carries the independently proved
compact-uniform positive residual limit from F075.raw.rev1. -/
theorem f075_raw_rev1_actual_uniform_certificate (S : ℝ) :
    TendstoUniformlyOn
      (fun m s => suzukiOddSourceUpperPartialSum m s)
      suzukiProposition118SourceTPlus atTop (Set.Icc (3 : ℝ) S) :=
  f075_raw_rev1_actual_source_uniform_on_compact S


/-- Scalar six-tail vanishing is now an explicit raw.rev2 dependency. It
does not yet identify this scalar majorant with the ordered-domain integral. -/
theorem f075_raw_rev2_six_scalar_tail_certificate
    (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h) :
    Tendsto
      (fun epsilon : ℝ =>
        3 * (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon) +
          (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  f075_raw_rev2_six_scalar_tail_tendsto_zero C h hC hh

end

/-- The raw.rev2 consumer now carries the exact six-slot ordered tail limit,
not merely the scalar polynomial majorant. -/
theorem f075_raw_rev2_six_ordered_tail_certificate
    (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h) :
    Tendsto
      (fun epsilon : ℝ =>
        3 * (C * f075OrderedTailIntegral 2 h epsilon +
             C * f075OrderedTailIntegral 3 h epsilon +
             C * f075OrderedTailIntegral 4 h epsilon) +
          (C * f075OrderedTailIntegral 2 h epsilon +
             C * f075OrderedTailIntegral 3 h epsilon +
             C * f075OrderedTailIntegral 4 h epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  f075_raw_rev2_six_ordered_tail_tendsto_zero C h hC hh

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_raw_common_history_witness

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_actual_uniform_certificate

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_six_scalar_tail_certificate

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_six_ordered_tail_certificate
