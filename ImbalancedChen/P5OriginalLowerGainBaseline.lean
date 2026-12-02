import ImbalancedChen.P5OriginalLowerGainRawLimit

/-!
The original ordinary baseline, six full historical integrals and source-bank
restoration on one finite policy. The buffer and mesh are chosen before the
large-N threshold. This is a density theorem, not a numerical endpoint or a
prime-progression estimate. Its S1 consumer may leave nonnegative gains
uncredited while retaining the very same original policy.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory

/-- The literal six full-history gains with their original multiplicities. -/
def lowerGainFullGrouped (Sa Sh : CompactStart) : ℝ :=
  3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
      lowerGainFullFiveIntegral Sa) +
    (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
      lowerGainFullFiveIntegral Sh)

/-- The actual unbuffered ordinary roots, six historical gains and the
single original restoration integral, in grouped-start (not quarter) units. -/
def lowerGainFullRestoredBaseline (Sa Sh : CompactStart) : ℝ :=
  lowerGainOrdinaryGrouped 0 + lowerGainFullGrouped Sa Sh +
    ∑ box ∈ sourceBank,
      ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
        restoreKernel (restoreCap box) t

/-- Continuity of the existing genuine lower factor pays the root buffer.
It is used only at the two original ordinary residuals, both strictly > 2. -/
theorem continuousAt_lowerGainOrdinaryGrouped_zero :
    ContinuousAt lowerGainOrdinaryGrouped 0 := by
  have ha : ContinuousAt suzukiContinuousLowerFactor
      (baselineCap 0 / (417 / 5000 : ℝ)) :=
    continuousOn_actualExtendedThirdCanonicalLowerFactor.continuousAt
      (Ici_mem_nhds (by norm_num [baselineCap]))
  have hh : ContinuousAt suzukiContinuousLowerFactor
      (baselineCap 0 / (19 / 125 : ℝ)) :=
    continuousOn_actualExtendedThirdCanonicalLowerFactor.continuousAt
      (Ici_mem_nhds (by norm_num [baselineCap]))
  have hqa : ContinuousAt (fun rho : ℝ => baselineCap rho / (417 / 5000 : ℝ)) 0 := by
    unfold baselineCap
    fun_prop
  have hqh : ContinuousAt (fun rho : ℝ => baselineCap rho / (19 / 125 : ℝ)) 0 := by
    unfold baselineCap
    fun_prop
  exact (((ha.comp (f := fun rho : ℝ => baselineCap rho / (417 / 5000 : ℝ)) hqa).const_mul
    (2 * Real.exp (-Real.eulerMascheroniConstant) / (417 / 5000 : ℝ))).const_mul 3).add
      ((hh.comp (f := fun rho : ℝ => baselineCap rho / (19 / 125 : ℝ)) hqh).const_mul
        (2 * Real.exp (-Real.eulerMascheroniConstant) / (19 / 125 : ℝ)))

/-- The actual two ordinary roots in the manuscript normalization.
No saved L1/L2 endpoint or old enhanced-L2 budget identity is assumed. -/
theorem lowerGainOrdinaryGrouped_zero :
    lowerGainOrdinaryGrouped 0 =
      3 * ((4 / (417 / 5000 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (417 / 5000 : ℝ))) +
      (4 / (19 / 125 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (19 / 125 : ℝ)) := by
  have hfactor (s w : ℝ) :
      (2 * Real.exp (-Real.eulerMascheroniConstant) / w) *
        suzukiContinuousLowerFactor s =
          (4 / w) * thirdTailLowerFactor s := by
    have h := OriginalU2CoupledRecurrenceSourceOnly.lower_source s
    change thirdTailLowerFactor s = suzukiContinuousLowerFactor s /
      OriginalU2CoupledRecurrenceSourceOnly.A at h
    have heq := (eq_div_iff OriginalU2CoupledRecurrenceSourceOnly.A_pos.ne').mp h
    rw [← heq]
    calc
      _ = ((2 * Real.exp (-Real.eulerMascheroniConstant)) *
          OriginalU2CoupledRecurrenceSourceOnly.A) / w * thirdTailLowerFactor s := by ring
      _ = _ := by rw [P1FourthNearOneKernel.normalization]
  unfold lowerGainOrdinaryGrouped
  simp only [baselineCap, sub_zero, hfactor]

/-- Source-instantiated F089 start density. The source-history ceiling and
the ordinary-root continuity radius are fixed first; the accepted common
full-integral consumer then chooses the SAME cutoff, mesh, buffer and rho.
Only after those choices is N allowed to tend to infinity.

The conclusion retains the entire actual six-integral baseline. It asserts
neither their saved numerical endpoints nor a final eleven-term count. -/
theorem exists_originalLowerSource_full_baseline_raw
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
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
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
  have hcap : 0 < min rhoH (r / 2) := lt_min hRhoH (half_pos hr)
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
      he, hrho, hrhoMax, hrhoCap, hma, hmh, happrox, _hSixN⟩ :=
    exists_originalLowerGain_common_full_limit Sa Sh hSa hSh
      (min rhoH (r / 2)) hcap (delta / 4) hd4
  have hTa' := hTa.trans hSa
  have hTh' := hTh.trans hSh
  have hhist := sourceBank_history_of_le
    (hrhoCap.trans (min_le_left _ _)) hhistH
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
  refine ⟨Ta, Th, m, e, rho, hTa', hTh', heps, hea, heh,
    he, hrho, hrhoMax, hma, hmh, hhist, max N1 2, le_max_right _ _, ?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hb := (hN1 N ((le_max_left _ _).trans hN) ⟨by omega, hEven⟩).le
  have hs := (le_div_iff₀ (singularSeries_pos N)).mp hb
  exact (div_le_iff₀ hlog).mpr hs

/-- S1 may retain the exact same policy while crediting only the second
start's third gain and the already certified restoration. No negative
cost is removed, and no saved I3 endpoint is postulated. -/
theorem ordinary_third_restore_le_full_baseline (Sa Sh : CompactStart) :
    lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
      (5900940623085383187303 : ℝ) / 2 ^ 80 ≤
        lowerGainFullRestoredBaseline Sa Sh := by
  have ha3 := lowerGainFullThreeIntegral_nonneg Sa
  have ha4 := lowerGainFullFourIntegral_nonneg Sa
  have ha5 := lowerGainFullFiveIntegral_nonneg Sa
  have hh4 := lowerGainFullFourIntegral_nonneg Sh
  have hh5 := lowerGainFullFiveIntegral_nonneg Sh
  have hr := sourceRestoreIntegral_bound
  unfold lowerGainFullRestoredBaseline lowerGainFullGrouped
  linarith

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
