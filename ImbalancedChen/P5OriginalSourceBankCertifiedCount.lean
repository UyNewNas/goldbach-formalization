import ImbalancedChen.P5OriginalSourceBankCertifiedGain
import ImbalancedChen.P5OriginalSourceBankRestoredCount
import ImbalancedChen.P5OriginalStartsClassicalTail

/-!
The complete F073 numerical certificate enters the actual grouped
`3 U1 + U2` counting inequality.  The old second-start policy is the
literal boxed selector from the restoration limit.  The first start
and restored second start use the same beta parameter and fine mesh.
The signed sharp-prime errors keep exactly those physical coefficients.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount
open P5OriginalStartsClassicalTail

/-- The full source-bank restoration gain, less any prescribed positive
density reserve, in the actual grouped count. The old-policy density
and the two same-coefficient signed errors remain literal quantities.
The source buffer is fixed before the fine mesh and the target. -/
theorem exists_sourceBank_restored_certified_count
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
            3 * sharpError epsilon N (cutoffA N) tau ra +
              sharpError epsilon N (cutoffH N) tau rh -
                eta * singularNormalization N ≤
                  3 * currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  have hd9 : 0 < delta / 9 := by positivity
  obtain ⟨epsilon, he, heSmall, heMax, hcount⟩ :=
    exists_sourceBank_restored_starts_count_and_level_paid_rounding
      (delta / 9) eta epsilonMax hd9 heta hepsilonMax
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  obtain ⟨rho, hrho, hrhoMax, hgain⟩ :=
    exists_sourceBank_restored_certified_raw_gain Sh bank buffer hb hSh hShEpsilon
  refine ⟨rho, hrho, hrhoMax, ?_⟩
  intro tauMax htMax
  obtain ⟨tau, htau, htauMax, htauPhysical, Nc, hNc, hcountN⟩ :=
    hcount Sa Sh ma mh Ta bank hSa hSh buffer rho tauMax hrho.le hrhoMax htMax
  obtain ⟨Nr, _hNr, hraw⟩ := hgain (delta / 9) hd9
  refine ⟨tau, htau, htauMax, htauPhysical, max Nc Nr,
    hNc.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNcN := (le_max_left Nc Nr).trans hN
  have hNrN := (le_max_right Nc Nr).trans hN
  obtain ⟨hc, ha, hh⟩ := hcountN N hNcN hEven
  have hg := hraw N hNrN hEven
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let oldH := retainEven (boxedPlan Sh (select Sh bank buffer) buffer rho)
    (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
  change rawFullStart N (cutoffH N) oldH +
    ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta / 9) *
      singularSeries N / Real.log (N : ℝ) ≤ rawFullStart N (cutoffH N) rh at hg
  dsimp only
  refine ⟨?_, ha, hh⟩
  have hmain :
      3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) oldH +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
          singularSeries N / Real.log (N : ℝ) ≤
      3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
        8 * (delta / 9) * singularSeries N / Real.log (N : ℝ) := by
    calc
      _ = 3 * rawFullStart N (cutoffA N) ra +
          (rawFullStart N (cutoffH N) oldH +
            ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta / 9) *
              singularSeries N / Real.log (N : ℝ)) -
          8 * (delta / 9) * singularSeries N / Real.log (N : ℝ) := by ring
      _ ≤ _ := by linarith only [hg]
  have hpi := mul_le_mul_of_nonneg_left hmain
    (Nat.cast_nonneg (chenPrimePrefix N).card : (0 : ℝ) ≤ (chenPrimePrefix N).card)
  change ((chenPrimePrefix N).card : ℝ) *
    (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) oldH +
      ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
        singularSeries N / Real.log (N : ℝ)) +
    3 * sharpError epsilon N (cutoffA N) tau ra +
      sharpError epsilon N (cutoffH N) tau rh - eta * singularNormalization N ≤ _
  linarith only [hpi, hc]

/-- The certified restoration contribution in the actual grouped count,
after paying the classical short-modulus range and the full prime-divisor
mean correction. The remaining two singleton PP tails retain the same
rounded physical coefficients as the original count. Their smallness is
a separate distribution obligation. -/
theorem exists_sourceBank_restored_certified_count_beyond_classical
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
            3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
              compiledTailPP B epsilon N (cutoffH N) tau rh -
                eta * singularNormalization N ≤
                  3 * currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨B, hB, herrors⟩ :=
    eventually_sourceBank_restored_starts_sharpError_sub_tailPP_normalized
      (eta / 2) (half_pos heta)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp herrors
  obtain ⟨epsilon, he, heSmall, heMax, hcount⟩ :=
    exists_sourceBank_restored_certified_count delta (eta / 2) epsilonMax
      hd (half_pos heta) hepsilonMax
  refine ⟨B, hB, epsilon, he, heSmall, heMax, ?_⟩
  intro Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  obtain ⟨rho, hrho, hrhoMax, hmesh⟩ :=
    hcount Sa Sh ma mh Ta bank hSa hSh hShEpsilon buffer hb
  refine ⟨rho, hrho, hrhoMax, ?_⟩
  intro tauMax htMax
  obtain ⟨tau, htau, htauMax, htauPhysical, Nc, hNc, hcountN⟩ := hmesh tauMax htMax
  refine ⟨tau, htau, htauMax, htauPhysical, max Nc Ne,
    hNc.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNcN := (le_max_left Nc Ne).trans hN
  have hNeN := (le_max_right Nc Ne).trans hN
  obtain ⟨hc, ha, hh⟩ := hcountN N hNcN hEven
  have herr := hNe N hNeN Sa Sh ma mh Ta bank buffer rho epsilon tau
    hrho.le hrhoMax he heSmall htau htauPhysical
  have htailLower := (abs_le.mp herr).1
  dsimp only
  refine ⟨?_, ha, hh⟩
  linarith only [hc, htailLower]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
