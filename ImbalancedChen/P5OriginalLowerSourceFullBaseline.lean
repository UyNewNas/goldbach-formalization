import ImbalancedChen.P5OriginalLowerGainBaseline
import ImbalancedChen.P5OriginalLowerSourceCommonPhysical

/-!
The complete original start baseline reaches the two actual physical lower
coefficients. A single small-beta parameter is chosen before the finite
source policies; a single rounding mesh and a common target threshold then
serve both starts. The full F089 start density and its weaker S1 credit use
these identical objects. This supplies no prime-progression estimate or
numerical value for the historical third integral, and proves no hLower.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/-- The original ordinary roots, all six full historical gains and the
single restoration term form a genuine lower density for the SAME two
physical coefficients. Half of delta pays the raw-baseline approximation;
the other half pays the already proved common beta/rounding handoff.

The S1 inequality in the very same conclusion credits only the h-start
third integral and the certified restoration floor. It neither deletes
the other actions nor changes any physical coefficient or target threshold.
-/
theorem exists_originalLowerSource_full_baseline_physical
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
        Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
        (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
        0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
        logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
        logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
        (∀ box ∈ sourceBank,
          m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
        ∀ tauMax : ℝ, 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
            tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
          ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
            (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicyFromTable Th
            (originalLowerSourceTable Th m e rho) rho N
          let carrierA := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N)
          let carrierH := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N)
          let physicalA := P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
          let physicalH := P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
          (∀ n : ℤ, physicalDivisorSum carrierA physicalA n.natAbs ≤
            actualSmallRoughIndicator N (cutoffA N) n) ∧
          (∀ n : ℤ, physicalDivisorSum carrierH physicalH n.natAbs ≤
            actualSmallRoughIndicator N (cutoffH N) n) ∧
          (∀ q : ℕ, |physicalA q| ≤ 1) ∧
          (∀ q : ℕ, |physicalH q| ≤ 1) ∧
          ((lowerGainFullRestoredBaseline Sa Sh - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH) ∧
          ((lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
              (5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH) ∧
          (∀ q : ℕ, physicalA q ≠ 0 →
            (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, physicalH q ≠ 0 →
            (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, hepsilon, hepsilonSmall, hepsilonMax', hphysical⟩ :=
    exists_originalLowerSource_common_physical_density
      (delta / 2) epsilonMax (half_pos hd) hepsilonMax
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
      he, hrho, hrhoMax, hma, hmh, hhist, Nr, hNr, hraw⟩ :=
    exists_originalLowerSource_full_baseline_raw Sa Sh hSa hSh (delta / 2) (half_pos hd)
  refine ⟨epsilon, hepsilon, hepsilonSmall, hepsilonMax', Ta, Th, m, e, rho,
    hTa, hTh, heps, hea, heh, he, hrho, hrhoMax, hma, hmh, hhist, ?_⟩
  intro tauMax htMax
  obtain ⟨tau, htau, htauMax, htauPhysical, Np, _hNp, hphysicalN⟩ :=
    hphysical m Ta Th e rho tauMax hTa hTh hrho.le hrhoMax htMax
  refine ⟨tau, htau, htauMax, htauPhysical, max Nr Np,
    hNr.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNr' : Nr ≤ N := (le_max_left _ _).trans hN
  have hNp' : Np ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hNr.trans hNr'
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hrawN := hraw N hNr' hEven
  obtain ⟨hminorA, hminorH, habsA, habsH, hdensity, hsuppA, hsuppH⟩ :=
    hphysicalN N hNp' hEven
  let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
    (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Th
    (originalLowerSourceTable Th m e rho) rho N
  let carrierA := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) (cutoffA N)
  let carrierH := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N)
  let physicalA := P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
    (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
  let physicalH := P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
  change (lowerGainFullRestoredBaseline Sa Sh - delta / 2) *
    singularSeries N / Real.log (N : ℝ) ≤
      3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh at hrawN
  change 3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
    (delta / 2) * singularSeries N / Real.log (N : ℝ) ≤
      3 * physicalDensitySum carrierA physicalA +
        physicalDensitySum carrierH physicalH at hdensity
  have hFull : (lowerGainFullRestoredBaseline Sa Sh - delta) *
      singularSeries N / Real.log (N : ℝ) ≤
        3 * physicalDensitySum carrierA physicalA +
          physicalDensitySum carrierH physicalH := by
    calc
      _ = (lowerGainFullRestoredBaseline Sa Sh - delta / 2) *
          singularSeries N / Real.log (N : ℝ) -
          (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
      _ ≤ _ := (sub_le_sub_right hrawN _).trans hdensity
  have hS1 : (lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
        (5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
      singularSeries N / Real.log (N : ℝ) ≤
        3 * physicalDensitySum carrierA physicalA +
          physicalDensitySum carrierH physicalH := by
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (ordinary_third_restore_le_full_baseline Sa Sh) delta)
        (singularSeries_pos N).le) hlog.le).trans hFull
  dsimp only
  exact ⟨hminorA, hminorH, habsA, habsH, hFull, hS1, hsuppA, hsuppH⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
