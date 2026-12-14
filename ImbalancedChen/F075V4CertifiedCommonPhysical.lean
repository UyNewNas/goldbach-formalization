import ImbalancedChen.F075V4RawCommonHistory
import ImbalancedChen.P5OriginalLowerGainBaseline
import ImbalancedChen.F075V4CommonPhysicalEach

/-!
F075 V4: exact certified restoration floor, common-history raw density,
and the two actual physical outputs. The raw witness is fixed first;
the uniform physical compiler is instantiated at that identical witness.
The original 3+1 grouping pays half the requested reserve in raw
approximation and half in physical realization.
Source candidate only; no signed PP or endpoint theorem is claimed.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/-- Replace only the certified restoration integral by its exact rational
lower bound. The other six original gains retain their original values. -/
def f075CertifiedFullBaseline (Sa Sh : CompactStart) : ℝ :=
  lowerGainOrdinaryGrouped 0 + lowerGainFullGrouped Sa Sh +
    (5900940623085383187303 : ℝ) / 2 ^ 80

theorem f075_certifiedFullBaseline_le (Sa Sh : CompactStart) :
    f075CertifiedFullBaseline Sa Sh ≤ lowerGainFullRestoredBaseline Sa Sh := by
  unfold f075CertifiedFullBaseline lowerGainFullRestoredBaseline
  exact add_le_add_left sourceRestoreIntegral_bound _

/-- One raw witness and its literal physical compiler, with an exact
F073 numerical credit. The separate physical minorants, density reserves
and carrier conditions are kept alongside the certified grouped bound. -/
theorem exists_f075_certified_common_physical_density
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta epsilonMax tauMax : ℝ) (hd : 0 < delta)
    (hepsilonMax : 0 < epsilonMax) (htauMax : 0 < tauMax) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho epsilon tau : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      F075RestoreSeparation Th m e rho ∧
      (∃ d : ℝ, 0 < d ∧ F075RestoreGateReserve rho d) ∧
      |lowerGainOrdinaryGrouped rho - lowerGainOrdinaryGrouped 0| < delta / 8 ∧
      |(3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
              lowerGainFiveIntegral Ta m e rho) +
            (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
              lowerGainFiveIntegral Th m e rho)) -
        lowerGainFullGrouped Sa Sh| < delta / 8 ∧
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
      0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      0 < tau ∧ tau ≤ tauMax ∧ tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        (3 * f075HistoricalMissMass Ta m rho N + f075HistoricalMissMass Th m rho N < delta / 8) ∧
        (∀ d : ℕ, d0 ≤ d →
          |(3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
                  actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
                  actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
                (actualLowerStageGain Th m e rho (19 / 125) 2 N +
                  actualLowerStageGain Th m e rho (19 / 125) 3 N +
                  actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
              Real.log (N : ℝ) / singularSeries N -
            f075FiniteMixedSixGain Ta Th m e rho d N| < delta / 8) ∧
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
        ((rawFullStart N (cutoffA N) ra -
            (delta / 2) * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierA physicalA) ∧
          (rawFullStart N (cutoffH N) rh -
            (delta / 2) * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierH physicalH) ∧
          (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
            (delta / 2) * singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH)) ∧
        (∀ q : ℕ, physicalA q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
        (∀ q : ℕ, physicalH q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
        (∀ q : ℕ, physicalA q ≠ 0 →
          q ∈ carrierA ∧ Squarefree q ∧ q.Coprime N) ∧
        (∀ q : ℕ, physicalH q ≠ 0 →
          q ∈ carrierH ∧ Squarefree q ∧ q.Coprime N) ∧
        ((f075CertifiedFullBaseline Sa Sh - delta) * singularSeries N /
            Real.log (N : ℝ) ≤
          3 * physicalDensitySum carrierA physicalA +
            physicalDensitySum carrierH physicalH) := by
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh,
    he, hrho, hrhoMax, hma, hmh, hhist, hsep, hreserve, hOrd, happrox, hSix,
    d0, hd0, Nr, hNr, hraw⟩ :=
    exists_f075_raw_common_history_witness Sa Sh hSa hSh (delta / 2) (half_pos hd)
  obtain ⟨epsilon, hepsilon, hepsilonSmall, hepsilonM, hphysical⟩ :=
    exists_originalLowerSource_common_physical_density_each
      (delta / 2) epsilonMax (half_pos hd) hepsilonMax
  obtain ⟨tau, htau, htauM, htauPhysical, Np, hNp, hphys⟩ :=
    hphysical m Ta Th e rho tauMax hTa hTh hrho.le hrhoMax htauMax
  have hOrd' := hOrd
  have happrox' := happrox
  rw [show delta / 2 / 4 = delta / 8 by ring] at hOrd' happrox'
  refine ⟨Ta, Th, m, e, rho, epsilon, tau, hTa, hTh, heps, hea, heh,
    he, hrho, hrhoMax, hma, hmh, hhist, hsep, hreserve, hOrd', happrox', hSix, hepsilon, hepsilonSmall, hepsilonM,
    htau, htauM, htauPhysical, d0, hd0, max Nr Np, hNr.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNrN := (le_max_left Nr Np).trans hN
  have hNpN := (le_max_right Nr Np).trans hN
  have hN2 := hNr.trans hNrN
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hN1
  obtain ⟨hwall, hfinite, hr⟩ := hraw N hNrN hEven
  rw [show delta / 2 / 4 = delta / 8 by ring] at hwall
  have hfinite' := hfinite
  rw [show delta / 2 / 4 = delta / 8 by ring] at hfinite'
  refine ⟨hwall, hfinite', ?_⟩
  obtain ⟨hminA, hminH, hunitA, hunitH, hdens, hlevelA, hlevelH,
    harithA, harithH⟩ := hphys N hNpN hEven
  dsimp only at hr hdens ⊢
  refine ⟨hminA, hminH, hunitA, hunitH, hdens, hlevelA, hlevelH,
    harithA, harithH, ?_⟩
  have hcertScaled :
      (f075CertifiedFullBaseline Sa Sh - delta / 2) * singularSeries N / Real.log (N : ℝ) ≤
      (lowerGainFullRestoredBaseline Sa Sh - delta / 2) * singularSeries N /
        Real.log (N : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (f075_certifiedFullBaseline_le Sa Sh) (delta / 2))
        (singularSeries_pos N).le) hlog.le
  have hrawCert := hcertScaled.trans hr
  have hsplit :
      (f075CertifiedFullBaseline Sa Sh - delta) * singularSeries N / Real.log (N : ℝ) =
      (f075CertifiedFullBaseline Sa Sh - delta / 2) * singularSeries N /
        Real.log (N : ℝ) -
      (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
  rw [hsplit]
  exact (sub_le_sub_right hrawCert _).trans hdens.2.2

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_certifiedFullBaseline_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_certified_common_physical_density
