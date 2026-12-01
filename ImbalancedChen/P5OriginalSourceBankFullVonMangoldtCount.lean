import ImbalancedChen.P5OriginalSourceBankCertifiedCount
import ImbalancedChen.P5OriginalStartsFullVonMangoldtTail

/-!
The certified restored 3U1 + U2 count with the same beta-attached
physical coefficients on the full normalized von Mangoldt carriers.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount P5OriginalStartsSmoothTail

/-- The unchanged actual restoration gain with both full weighted
von Mangoldt PP terms on their genuine compiled coefficients. -/
theorem exists_sourceBank_restored_certified_fullVonMangoldt_count
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1)
    (delta eta epsilonMax : ℝ) (hd : 0 < delta) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh),
        Sa.start = .first → Sh.start = .second → (Sh.epsilon : ℝ) ≤ 1 / 25 →
        ∀ (buffer : ℚ), 0 < buffer →
        ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
          ∀ tauMax : ℝ, 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
            tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
          ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let oldH := retainEven (boxedPlan Sh (select Sh bank buffer) buffer rho)
            (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          (((chenPrimePrefix N).card : ℝ) *
            (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) oldH +
              ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
                singularSeries N / Real.log (N : ℝ)) +
            3 * compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffH N) tau rh -
                eta * singularNormalization N ≤
                  3 * currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, hcount⟩ :=
    exists_sourceBank_restored_certified_count
      delta (eta / 2) epsilonMax hd (half_pos heta) hepsilonMax
  obtain ⟨Nv, hNv⟩ := Filter.eventually_atTop.mp
    (eventually_sourceBank_restored_starts_sharpError_sub_fullVonMangoldt_normalized
      kappa hk hk1 (eta / 2) (half_pos heta))
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  obtain ⟨rho, hrho, hrhoMax, hmesh⟩ :=
    hcount Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  refine ⟨rho, hrho, hrhoMax, ?_⟩
  intro tauMax htMax
  obtain ⟨tau, htau, htauMax, htauPhysical, Nc, hNc, hcountN⟩ := hmesh tauMax htMax
  refine ⟨tau, htau, htauMax, htauPhysical, max Nc Nv,
    hNc.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  obtain ⟨hc, hA, hH⟩ := hcountN N ((le_max_left Nc Nv).trans hN) hEven
  have herr := hNv N ((le_max_right Nc Nv).trans hN) hEven Sa Sh ma mh Ta bank buffer
    rho epsilon tau hrho.le hrhoMax he heSmall htau htauPhysical
  dsimp only
  exact ⟨by linarith only [hc, (abs_le.mp herr).1], hA, hH⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
