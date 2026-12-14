import ImbalancedChen.F075V4CertifiedCommonPhysical
import ImbalancedChen.P5OriginalS1StartCount
import ImbalancedChen.P5OriginalLowerGainOrdinaryFactorEndpoint

/-!
F075 V4 terminal bridge to the original S1 count consumer.

The raw.rev1/raw.rev2 witness, the W-inclusive source table, the same-rho
physical minorants, and the actual signed singleton-PP remainder are
combined on one selected pair of policies. The theorem intentionally
RETURNS the same-policy compiledTailPP term. It does not assert that this
signed remainder is small or nonnegative.
Source candidate pending strict compile and independent replay.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount
open P5OriginalCoefficientArithmetic
open P5OriginalStartsOneSidedCentre
open P5OriginalStartsClassicalTail (compiledTailPP eventually_grouped_starts_lower_with_tailPP)
open MathlibNt.SieveTheory

def f075S1Base : ℝ :=
  3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 +
    3 / 32 + slantedRestoration

theorem f075S1Base_ge_one : 1 ≤ f075S1Base := by
  norm_num [f075S1Base, savedL1, savedL2, ordinaryStartChange,
    removedH248, slantedRestoration]

/-- The V4 certified baseline contains the original ordinary-start
endpoint, the certified second-start third integral, and the F073
restoration floor. The remaining five nonnegative historical gains are
retained; none is replaced or counted twice. -/
theorem f075_certified_baseline_ge_s1Base (Sa Sh : CompactStart) :
    f075S1Base ≤ f075CertifiedFullBaseline Sa Sh := by
  have hOrd :
      3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 ≤
        lowerGainOrdinaryGrouped 0 := by
    rw [lowerGainOrdinaryGrouped_zero]
    exact original_grouped_ordinary_factor_endpoint
  have hThird :
      (3 / 32 : ℝ) ≤ lowerGainFullThreeIntegral Sh :=
    LowerGainThreeCertificate.three_div_32_le_lowerGainFullThreeIntegral_second Sh rfl
  have hA3 := lowerGainFullThreeIntegral_nonneg Sa
  have hA4 := lowerGainFullFourIntegral_nonneg Sa
  have hA5 := lowerGainFullFiveIntegral_nonneg Sa
  have hH4 := lowerGainFullFourIntegral_nonneg Sh
  have hH5 := lowerGainFullFiveIntegral_nonneg Sh
  have hRestore :
      slantedRestoration =
        (5900940623085383187303 : ℝ) / 2 ^ 80 := by
    norm_num [slantedRestoration]
  unfold f075S1Base f075CertifiedFullBaseline lowerGainFullGrouped
  nlinarith only [hOrd, hThird, hA3, hA4, hA5, hH4, hH5, hRestore]

/-- One V4 raw.rev1/raw.rev2 witness, one physical coefficient pair and
the original S1 count. The only unproved terminal payment is displayed
explicitly as the signed PP tail of those exact rounded policies. -/
theorem exists_f075_v4_S1_count_with_tailPP
    (delta epsilonMax : ℝ) (hdelta : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho epsilon tau : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      F075RestoreSeparation Th m e rho ∧
      0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      0 < tau ∧ tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
        ∀ᶠ N : ℕ in atTop, Even N →
          (∀ d : ℕ, d0 ≤ d →
            |(3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
                    actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
                    actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
                  (actualLowerStageGain Th m e rho (19 / 125) 2 N +
                    actualLowerStageGain Th m e rho (19 / 125) 3 N +
                    actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
                Real.log (N : ℝ) / singularSeries N -
              f075FiniteMixedSixGain Ta Th m e rho d N| < (min (delta / 2) 1) / 8) ∧
          let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
            (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicyFromTable Th
            (originalLowerSourceTable Th m e rho) rho N
          (f075S1Base - delta) * singularNormalization N +
            (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
              compiledTailPP B epsilon N (cutoffH N) tau rh) ≤
            3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  let margin : ℝ := min (delta / 2) 1
  have hm : 0 < margin := lt_min (half_pos hdelta) zero_lt_one
  have hm1 : margin ≤ 1 := min_le_right _ _
  have hmd : margin ≤ delta / 2 := min_le_left _ _
  have hbase : 1 ≤ f075S1Base := f075S1Base_ge_one
  have hc : 0 ≤ f075S1Base - margin := by linarith
  obtain ⟨B, hB, hcount⟩ :=
    eventually_grouped_starts_lower_with_tailPP
      (f075S1Base - margin) (delta / 2) hc (half_pos hdelta)
  let Sa : CompactStart := ⟨.first, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩
  let Sh : CompactStart := ⟨.second, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩
  obtain ⟨Ta, Th, m, e, rho, epsilon, tau,
      hTa, hTh, hepsEq, hea, heh, he, hrho, hrhoMax, hma, hmh, hhist, hsep,
      _hOrd, _hApprox, _hRawLimit, hepsilon, hepsilonSmall, hepsilonMax',
      htau, htauMax, _htauLevel, d0, hd0, N0, hN0, hphysical⟩ :=
    exists_f075_certified_common_physical_density Sa Sh rfl rfl margin
      epsilonMax 1 hm hepsilonMax (by norm_num)
  have hbaseCredit := f075_certified_baseline_ge_s1Base Sa Sh
  refine ⟨B, hB, Ta, Th, m, e, rho, epsilon, tau,
    hTa, hTh, hepsEq, hea, heh, he, hrho, hrhoMax, hma, hmh, hhist, hsep,
    hepsilon, hepsilonSmall, hepsilonMax', htau, htauMax,
    d0, hd0, N0, hN0, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop N0, eventually_singularNormalization_pos]
    with N hcountN hN hnorm
  intro hEven
  obtain ⟨hfinite, hminA, hminH, hunitA, hunitH, hdens, hlevelA, hlevelH,
    harithA, harithH, hcert⟩ := hphysical N hN hEven
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr
      (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
    (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Th (originalLowerSourceTable Th m e rho) rho N
  have hscopeA : ∀ q : ℕ,
      P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
        (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
        q ≤ N := by
    intro q hq
    have hq' := hlevelA q hq
    exact_mod_cast hq'.le.trans hpow
  have hscopeH : ∀ q : ℕ,
      P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
        (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
        q ≤ N := by
    intro q hq
    have hq' := hlevelH q hq
    exact_mod_cast hq'.le.trans hpow
  have hbudget :
      (f075S1Base - margin) * (singularSeries N / Real.log (N : ℝ)) ≤
        (f075CertifiedFullBaseline Sa Sh - margin) *
          (singularSeries N / Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_right hbaseCredit margin)
      (div_nonneg (singularSeries_pos N).le hlog.le)
  have hdensity :
      (f075S1Base - margin) * (singularSeries N / Real.log (N : ℝ)) ≤
        3 * compiledDensity N (commonCap N) (commonPresieve epsilon N)
            (cutoffA N) tau (commonBetaLevel epsilon N) ra +
          compiledDensity N (commonCap N) (commonPresieve epsilon N)
            (cutoffH N) tau (commonBetaLevel epsilon N) rh := by
    calc
      _ ≤ (f075CertifiedFullBaseline Sa Sh - margin) *
            (singularSeries N / Real.log (N : ℝ)) := hbudget
      _ = (f075CertifiedFullBaseline Sa Sh - margin) *
            singularSeries N / Real.log (N : ℝ) := by ring
      _ ≤ 3 * physicalDensitySum
            (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
              (commonPresieve epsilon N) (cutoffA N))
            (P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
              (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)) +
          physicalDensitySum
            (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
              (commonPresieve epsilon N) (cutoffH N))
            (P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
              (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)) := hcert
      _ = _ := by rfl
  have hcountN := hcountN epsilon tau ra rh hEven hepsilon hepsilonSmall
    hscopeA hscopeH hdensity
  have hbudget2 : f075S1Base - delta ≤
      (f075S1Base - margin) - delta / 2 := by linarith
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hbudget2 hnorm.le) _).trans hcountN

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_certified_baseline_ge_s1Base
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_v4_S1_count_with_tailPP
