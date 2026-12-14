import ImbalancedChen.F075V4CertifiedCommonPhysical
import ImbalancedChen.F075V4RawPhysicalCommon
import ImbalancedChen.P5OriginalS1StartCount
import ImbalancedChen.P5OriginalLowerGainOrdinaryFactorEndpoint

/-!
F075 V4 terminal bridge to the original S1 count consumer.

The canonical raw-to-physical provider is used directly. It fixes the
original coarse tables, rho, W-inclusive sourceBank history, restoration
separation, raw.rev1/raw.rev2 certificate and physical coefficients on one
witness. The S1 count then consumes those exact physical policies and
returns their signed compiledTailPP remainder.
No smallness or sign is asserted for that remainder.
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

def f075S1StartA : CompactStart :=
  ⟨.first, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩

def f075S1StartH : CompactStart :=
  ⟨.second, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩

def f075S1Base : ℝ :=
  3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 +
    3 / 32 + slantedRestoration

theorem f075S1Base_ge_one : 1 ≤ f075S1Base := by
  norm_num [f075S1Base, savedL1, savedL2, ordinaryStartChange,
    removedH248, slantedRestoration]

/-- The original S1 numerical baseline is dominated by the certified
ordinary roots, six actual gains, and the exact F073 restoration floor. -/
theorem f075_certified_baseline_ge_s1Base (Sa Sh : CompactStart)
    (hSh : Sh.start = .second) :
    f075S1Base ≤ f075CertifiedFullBaseline Sa Sh := by
  have hOrd :
      3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 ≤
        lowerGainOrdinaryGrouped 0 := by
    rw [lowerGainOrdinaryGrouped_zero]
    exact original_grouped_ordinary_factor_endpoint
  have hThird :
      (3 / 32 : ℝ) ≤ lowerGainFullThreeIntegral Sh :=
    LowerGainThreeCertificate.three_div_32_le_lowerGainFullThreeIntegral_second Sh hSh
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

/-- One canonical V4 raw/physical witness feeds the S1 count. The raw
certificate retains the explicit six-slot ordered tail, finite-source
approximation, common history and restoration separation. The only
unpaid terminal term is the same-policy signed compiledTailPP. -/
theorem exists_f075_v4_S1_count_with_tailPP
    (delta epsilonMax : ℝ) (hdelta : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      F075RestoreSeparation Th m e rho ∧
      F075RawHistoryCertificate f075S1StartA f075S1StartH Ta Th m e rho ((min (delta / 2) 1) / 2) ∧
      ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
        tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧
          ∀ᶠ N : ℕ in atTop, Even N →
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
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, hepsEq, hea, heh, he, hrho, hrhoMax,
    hma, hmh, hhist, hsep, hRawCert,
    epsilon, hepsilon, hepsilonSmall, hepsilonMax', hPhysical⟩ :=
    exists_f075_raw_physical_common f075S1StartA f075S1StartH rfl rfl margin epsilonMax hm hepsilonMax
  obtain ⟨tau, htau, htauMax, htauLevel, N0, hN0, hPhysicalN⟩ :=
    hPhysical 1 (by norm_num)
  have hbaseCredit :
      f075S1Base ≤ lowerGainFullRestoredBaseline f075S1StartA f075S1StartH :=
    (f075_certified_baseline_ge_s1Base f075S1StartA f075S1StartH rfl).trans
      (f075_certifiedFullBaseline_le f075S1StartA f075S1StartH)
  refine ⟨B, hB, epsilon, hepsilon, hepsilonSmall, hepsilonMax',
    Ta, Th, m, e, rho, hTa, hTh, hepsEq, hea, heh, he, hrho, hrhoMax,
    hma, hmh, hhist, hsep, hRawCert, tau, htau, htauMax, htauLevel,
    N0, hN0, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop N0, eventually_singularNormalization_pos]
    with N hcountN hN hnorm
  intro hEven
  obtain ⟨_hwall, _hdivA, _hdivH, _habsA, _habsH, hsupportA, hsupportH, hphysBound,
    _hEachA, _hEachH, _harithA, _harithH⟩ :=
    hPhysicalN N hN hEven
  have hN2 : 2 ≤ N := hN0.trans hN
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
    exact_mod_cast (hsupportA q hq).le.trans hpow
  have hscopeH : ∀ q : ℕ,
      P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
        (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
        q ≤ N := by
    intro q hq
    exact_mod_cast (hsupportH q hq).le.trans hpow
  have hbudget :
      (f075S1Base - margin) * (singularSeries N / Real.log (N : ℝ)) ≤
        (lowerGainFullRestoredBaseline f075S1StartA f075S1StartH - margin) *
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
      _ ≤ (lowerGainFullRestoredBaseline f075S1StartA f075S1StartH - margin) *
            (singularSeries N / Real.log (N : ℝ)) := hbudget
      _ = (lowerGainFullRestoredBaseline f075S1StartA f075S1StartH - margin) *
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
              (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)) := hphysBound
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
