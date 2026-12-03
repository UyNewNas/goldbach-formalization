import ImbalancedChen.P5OriginalLowerSourceFullBaseline
import ImbalancedChen.P5OriginalLowerGainOrdinaryFactorEndpoint
import ImbalancedChen.Certificates.F089Third.Endpoint
import ImbalancedChen.P5OriginalStartsClassicalTail

/-! The S1 start count uses the ordinary endpoint, the second-start third
gain and restoration on the two actual full-history lower policies. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter
open scoped Classical
open P2OriginalLowerCompactStartCapConstructor P2LowerCapPlanIntegerRetention
open P5OriginalCoefficientArithmetic P5OriginalStartsCommonBetaCount
open P5OriginalStartsOneSidedCentre (compiledDensity)
open P5OriginalStartsClassicalTail (compiledTailPP eventually_grouped_starts_lower_with_tailPP)

/-- The actual S1 grouped start lower bound, with only the weighted signed
singleton tails on its selected policies still present in the count. -/
theorem exists_S1_grouped_starts_count_with_tailPP
    (delta epsilonMax : ℝ) (hdelta : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
        Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
        (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
        0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
        logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
        logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
        (∀ box ∈ sourceBank, m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
        ∀ tauMax : ℝ, 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧ tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
            ∀ᶠ N : ℕ in atTop, Even N →
              let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
                (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
              let rh := sourceBankRestoredPolicyFromTable Th
                (originalLowerSourceTable Th m e rho) rho N
              (3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 + 3 / 32 +
                slantedRestoration - delta) * singularNormalization N +
                (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
                  compiledTailPP B epsilon N (cutoffH N) tau rh) ≤
                3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  let base : ℝ := 3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 +
    3 / 32 + slantedRestoration
  let margin : ℝ := min (delta / 2) 1
  have hm : 0 < margin := lt_min (half_pos hdelta) zero_lt_one
  have hm1 : margin ≤ 1 := min_le_right _ _
  have hmd : margin ≤ delta / 2 := min_le_left _ _
  have hbase : 1 ≤ base := by
    norm_num [base, savedL1, savedL2, ordinaryStartChange, removedH248, slantedRestoration]
  obtain ⟨B, hB, hcount⟩ := eventually_grouped_starts_lower_with_tailPP
    (base - margin) (delta / 2) (sub_nonneg.mpr (hm1.trans hbase)) (half_pos hdelta)
  let Sa : CompactStart := ⟨.first, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩
  let Sh : CompactStart := ⟨.second, 1 / 10000, by norm_num, by norm_num [startCutoff]⟩
  obtain ⟨epsilon, hε, hεSmall, hεMax, Ta, Th, m, e, rho,
      hTa, hTh, hεeq, ha, hh, he, hr, hrMax, hma, hmh, hhist, hphysical⟩ :=
    exists_originalLowerSource_full_baseline_physical Sa Sh rfl rfl margin epsilonMax hm hepsilonMax
  refine ⟨B, hB, epsilon, hε, hεSmall, hεMax, Ta, Th, m, e, rho,
    hTa, hTh, hεeq, ha, hh, he, hr, hrMax, hma, hmh, hhist, ?_⟩
  intro tauMax htauMax
  obtain ⟨tau, htau, htm, ht, N0, hN0, hphysicalN⟩ := hphysical tauMax htauMax
  refine ⟨tau, htau, htm, ht, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop N0, eventually_singularNormalization_pos]
    with N hcountN hN hnorm
  intro hEven
  let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
    (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Th (originalLowerSourceTable Th m e rho) rho N
  obtain ⟨_, _, _, _, _, hdensity, hscopeA, hscopeH⟩ := hphysicalN N hN hEven
  have hOrd : 3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 ≤
      lowerGainOrdinaryGrouped 0 := by
    rw [lowerGainOrdinaryGrouped_zero]
    exact original_grouped_ordinary_factor_endpoint
  have hThird := LowerGainThreeCertificate.three_div_32_le_lowerGainFullThreeIntegral_second Sh rfl
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < N by have := hN0.trans hN; omega))
  have hbaseCredit : base ≤ lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
      (5900940623085383187303 : ℝ) / 2 ^ 80 := by
    have hRest : slantedRestoration = (5900940623085383187303 : ℝ) / 2 ^ 80 := by
      norm_num [slantedRestoration]
    dsimp only [base]
    linarith only [hOrd, hThird, hRest]
  have hdensity' : (base - margin) * (singularSeries N / Real.log (N : ℝ)) ≤
      3 * compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffA N)
        tau (commonBetaLevel epsilon N) ra +
      compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffH N)
        tau (commonBetaLevel epsilon N) rh := by
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_right hbaseCredit margin)
      (div_nonneg (singularSeries_pos N).le hlog.le)).trans ?_
    rw [← mul_div_assoc]
    exact hdensity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hN0.trans hN; omega)
  have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr
      (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  have hresult := hcountN epsilon tau ra rh hEven hε hεSmall
    (fun q hq => by exact_mod_cast (hscopeA q hq).le.trans hpow)
    (fun q hq => by exact_mod_cast (hscopeH q hq).le.trans hpow) hdensity'
  change (base - delta) * singularNormalization N +
    (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
      compiledTailPP B epsilon N (cutoffH N) tau rh) ≤ _
  have hbudget : base - delta ≤ base - margin - delta / 2 := by
    linarith only [hmd]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hbudget hnorm.le) _).trans hresult

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
