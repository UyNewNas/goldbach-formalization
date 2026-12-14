import ImbalancedChen.F075V4RawCommonHistory
import ImbalancedChen.F075V4CommonPhysicalEach
import ImbalancedChen.F075V4LabelCover

/-!
F075 V4: same-history raw-to-physical handoff.

The raw common-history witness is selected first, including the original
sourceBank restoration separation. The already existing physical supplier
then chooses one shared epsilon and, after the same coarse tables/rho are
fixed, one tau for the first and restored second starts. Their two half-loss
bounds compose to the requested final physical density bound. No new
distribution theorem or replacement policy is introduced.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P2LowerFiniteCellBetaCompiler
open P5OriginalStartsCommonBetaCount

/-- The raw side of the same-history certificate. It retains the ordinary
root reserve, six-integral approximation, normalized six-gain limit,
finite mixed-source approximation, and the raw lower bound on the literal
first-start and restored second-start policies. -/
def F075RawHistoryCertificate
    (Sa Sh Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho delta : ℝ) : Prop :=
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
  TendstoUniformlyOn
    (fun m s => suzukiOddSourceUpperPartialSum m s)
    suzukiProposition118SourceTPlus atTop (Set.Icc (3 : ℝ) 4) ∧
  Tendsto
    (fun epsilon : ℝ =>
      3 * ((36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 2 (19 / 125) epsilon +
           (36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 3 (19 / 125) epsilon +
           (36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 4 (19 / 125) epsilon) +
        ((36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 2 (19 / 125) epsilon +
         (36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 3 (19 / 125) epsilon +
         (36 / (1863 / 56000 : ℝ)^2) * f075OrderedTailIntegral 4 (19 / 125) epsilon))
    (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  (∃ d : ℝ, 0 < d ∧ F075ActualGateReserve Ta Th m e rho d) ∧
  F075CheckedLabelCover Ta m e rho ∧ F075CheckedLabelCover Th m e rho ∧
  F075NativeWCover Ta m e rho ∧ F075NativeWCover Th m e rho ∧
  ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ Nraw : ℕ, 2 ≤ Nraw ∧
    ∀ N : ℕ, Nraw ≤ N → Even N →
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
          3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh

/-- The same original coarse tables, restoration history and raw finite
source certificate feed the physical coefficient theorem. A single
epsilon, rho and tau are used for both starts. The raw reserve and the
physical beta/rounding reserve each consume delta/2, yielding the final
delta-loss physical density lower bound. -/
theorem exists_f075_raw_physical_common
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hE : 0 < epsilonMax) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      F075RestoreSeparation Th m e rho ∧
      F075RawHistoryCertificate Sa Sh Ta Th m e rho (delta / 2) ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      (∀ tauMax : ℝ, 0 < tauMax →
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
          (3 * f075HistoricalMissMass Ta m rho N + f075HistoricalMissMass Th m rho N < delta / 8) ∧
          (∀ n : ℤ, physicalDivisorSum carrierA physicalA n.natAbs ≤
            actualSmallRoughIndicator N (cutoffA N) n) ∧
          (∀ n : ℤ, physicalDivisorSum carrierH physicalH n.natAbs ≤
            actualSmallRoughIndicator N (cutoffH N) n) ∧
          (∀ q : ℕ, |physicalA q| ≤ 1) ∧
          (∀ q : ℕ, |physicalH q| ≤ 1) ∧
          (∀ q : ℕ, physicalA q ≠ 0 → (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, physicalH q ≠ 0 → (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (lowerGainFullRestoredBaseline Sa Sh - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH) ∧
          (rawFullStart N (cutoffA N) ra -
            (delta / 2) * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierA physicalA) ∧
          (rawFullStart N (cutoffH N) rh -
            (delta / 2) * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierH physicalH) ∧
          (∀ q : ℕ, physicalA q ≠ 0 →
            q ∈ carrierA ∧ Squarefree q ∧ q.Coprime N) ∧
          (∀ q : ℕ, physicalH q ≠ 0 →
            q ∈ carrierH ∧ Squarefree q ∧ q.Coprime N) := by
  have hd2 : 0 < delta / 2 := by linarith
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
      he, hrho, hrhoMax, hma, hmh, hhist, hsep, hreserve, hOrd, happrox, hSixN,
      hRawData⟩ :=
    exists_f075_raw_common_history_witness Sa Sh hSa hSh (delta / 2) hd2
  have hRawUniform :
      TendstoUniformlyOn
        (fun m s => suzukiOddSourceUpperPartialSum m s)
        suzukiProposition118SourceTPlus atTop (Set.Icc (3 : ℝ) 4) :=
    f075_raw_rev1_actual_source_uniform_on_compact 4
  let tailC : ℝ := 36 / (1863 / 56000 : ℝ)^2
  have hTailC : 0 ≤ tailC := by positivity
  have hTailH : 0 < (19 / 125 : ℝ) := by norm_num
  have hRawTail :=
    f075_raw_rev2_six_ordered_tail_certificate tailC (19 / 125) hTailC hTailH
  have hRawCert : F075RawHistoryCertificate Sa Sh Ta Th m e rho (delta / 2) :=
    ⟨hOrd, happrox, hSixN, hRawUniform, by simpa only [tailC] using hRawTail,
      exists_f075_actual_joint_gate_reserve Ta Th m e rho hreserve,
      f075_actual_checked_label_cover Ta m e rho,
      f075_actual_checked_label_cover Th m e rho,
      f075_actual_native_W_cover Ta m e rho he hma,
      f075_actual_native_W_cover Th m e rho he hmh,
      hRawData⟩
  obtain ⟨epsilon, hepsilon, heSmall, heMax, hPhysical⟩ :=
    exists_originalLowerSource_common_physical_density_each (delta / 2) epsilonMax hd2 hE
  refine ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
    he, hrho, hrhoMax, hma, hmh, hhist, hsep, hRawCert,
    epsilon, hepsilon, heSmall, heMax, ?_⟩
  intro tauMax htauMax
  obtain ⟨tau, htau, htauM, htauP, Nphys, hNphys, hPhysicalN⟩ :=
    hPhysical m Ta Th e rho tauMax hTa hTh hrho.le hrhoMax htauMax
  obtain ⟨d0, hd0, Nraw, hNraw, hRawN⟩ := hRawData
  refine ⟨tau, htau, htauM, htauP, max Nraw Nphys,
    le_trans hNraw (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNraw' : Nraw ≤ N := (le_max_left _ _).trans hN
  have hNphys' : Nphys ≤ N := (le_max_right _ _).trans hN
  have hraw := hRawN N hNraw' hEven
  have hphys := hPhysicalN N hNphys' hEven
  rcases hphys with ⟨hdivA, hdivH, habsA, habsH,
    ⟨hEachA, hEachH, hphysBound⟩, hsupportA, hsupportH, harithA, harithH⟩
  dsimp only at hphysBound
  have hwall := hraw.1
  rw [show delta / 2 / 4 = delta / 8 by ring] at hwall
  have hrawBound := hraw.2.2
  dsimp only at hrawBound
  dsimp only
  refine ⟨hwall, hdivA, hdivH, habsA, habsH, hsupportA, hsupportH, ?_,
    hEachA, hEachH, harithA, harithH⟩
  calc
    (lowerGainFullRestoredBaseline Sa Sh - delta) *
        singularSeries N / Real.log (N : ℝ)
        =
      (lowerGainFullRestoredBaseline Sa Sh - delta / 2) *
        singularSeries N / Real.log (N : ℝ) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
    _ ≤ (3 * rawFullStart N (cutoffA N) (retainEven
          (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
          (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N) +
          rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable Th
            (originalLowerSourceTable Th m e rho) rho N)) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by
      exact sub_le_sub_right hrawBound _
    _ ≤ 3 * physicalDensitySum
          (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N))
          (P2LowerFiniteCellBetaCompiler.rho
            (retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
              (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N)
            N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau
            (commonBetaLevel epsilon N)) +
        physicalDensitySum
          (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N))
          (P2LowerFiniteCellBetaCompiler.rho
            (sourceBankRestoredPolicyFromTable Th
              (originalLowerSourceTable Th m e rho) rho N)
            N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
            (commonBetaLevel epsilon N)) := by
      exact hphysBound

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_raw_physical_common
