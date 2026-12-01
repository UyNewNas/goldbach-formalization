import ImbalancedChen.P5OriginalSourceBankCertifiedCount
import ImbalancedChen.P5OriginalStartsSmoothTail

/-!
The certified source-bank restoration gain in the actual grouped count,
with the remaining singleton PP tails evaluated on the concrete smooth
profile from `P5OriginalStartsSmoothTail`. The parameter `kappa` is the
manuscript's lower-trim parameter κ₀. Here it is only a fixed boundary
parameter; the downstream smooth PP distribution licence remains open.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount
open P5OriginalStartsSmoothTail

/-- The exact F073 gain in the actual `3 U1 + U2` count after paying
the classical short range, the prime-divisor mean correction, and the
canonical upper endpoint and lower trim. Both smooth signed PP tails
retain the original physical coefficients and full-modulus carrier.
The boundary parameter κ₀ is fixed before the requested reserves; the
classical cutoff and shared beta are fixed before the policies and
buffer. No analytic smallness of these smooth PP tails is asserted. -/
theorem exists_sourceBank_restored_certified_smoothed_count
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1)
    (delta eta epsilonMax : ℝ) (hd : 0 < delta) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    ∃ B : ℝ, 0 ≤ B ∧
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
            3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh -
                eta * singularNormalization N ≤
                  3 * currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨B, hB, epsilon, he, heSmall, heMax, hcount⟩ :=
    exists_sourceBank_restored_certified_count_beyond_classical
      delta (eta / 2) epsilonMax hd (half_pos heta) hepsilonMax
  obtain ⟨Ns, hNs⟩ := Filter.eventually_atTop.mp
    (eventually_sourceBank_restored_starts_tailPP_sub_smooth_normalized
      kappa hk hk1 (eta / 2) (half_pos heta))
  refine ⟨B, hB, epsilon, he, heSmall, heMax, ?_⟩
  intro Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  obtain ⟨rho, hrho, hrhoMax, hmesh⟩ :=
    hcount Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  refine ⟨rho, hrho, hrhoMax, ?_⟩
  intro tauMax htMax
  obtain ⟨tau, htau, htauMax, htauPhysical, Nc, hNc, hcountN⟩ := hmesh tauMax htMax
  refine ⟨tau, htau, htauMax, htauPhysical, max Nc Ns,
    hNc.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNcN := (le_max_left Nc Ns).trans hN
  have hNsN := (le_max_right Nc Ns).trans hN
  obtain ⟨hc, ha, hh⟩ := hcountN N hNcN hEven
  have herr := hNs N hNsN hEven Sa Sh ma mh Ta bank buffer B rho epsilon tau
    hrho.le hrhoMax he heSmall htau htauPhysical
  have hsmoothLower := (abs_le.mp herr).1
  dsimp only
  refine ⟨?_, ha, hh⟩
  linarith only [hc, hsmoothLower]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
