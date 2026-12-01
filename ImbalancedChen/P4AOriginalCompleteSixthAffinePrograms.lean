import ImbalancedChen.P4AOriginalCompleteSixthAffineProgramsCore
import ImbalancedChen.P4AOriginalFourthFifthAffinePrograms

/-!
SOURCE ONLY / UNCOMPILED / NO KERNEL CREDIT.

All point-dependent original sixth guards are expanded into affine
comparisons. Saved rows, all eleven source actions and all nineteen later
actions remain in their original order. Later eligibility compares the
EXACT program for the current raw predecessor, not a rounded cap.
The code never asserts that an archived row passes its geometric checks.
-/
namespace ImbalancedChen.P4AOriginalCompleteSixthAffinePrograms
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram
open P4AOriginalFourthFifthAffinePrograms
open P1OriginalVariableFourthContinuation
open P5OriginalCommonRefinedConstructor P5OriginalCommonRefinedPreservation
open P4AOriginalCompleteSixthChronology

theorem savedProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : ℚ)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = (b : ℝ)) :
    (savedProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      savedExponent e q om N pre := by
  have hf := fifthAtSix_at_history (data e q om) b N pre hlen hb
  simp only [savedProgram, eval_maxRows, Finset.toList_toFinset,
    savedExponent, savedEligible, hlen, true_and, hb]
  congr 1
  · funext i
    apply propext
    simpa only [hf, fifth] using savedTests_exact (data e q om) b i
      (primeHistoryLogCoordinates N 6 pre)
  · funext i
    exact savedEndpoint_exact i _
  · exact hf

theorem elevenProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : ℚ)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = (b : ℝ)) :
    (elevenProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      elevenExponent e q om N pre := by
  have hf := fifthAtSix_at_history (data e q om) b N pre hlen hb
  simp only [elevenProgram, eval_maxRows, elevenExponent, eligibleSixth,
    hlen, true_and]
  congr 1
  · funext c
    apply propext
    simpa only [hf] using elevenTests_exact (data e q om) b c
      (primeHistoryLogCoordinates N 6 pre)
  · funext c
    exact elevenNewA_exact c _
  · exact savedProgram_at_history e q om N b pre hlen hb

theorem afterProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : ℚ)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = (b : ℝ))
    (j : ℕ) :
    (afterProgram (data e q om) b j).eval (primeHistoryLogCoordinates N 6 pre) =
      afterLater e q om N pre j := by
  induction j with
  | zero => exact elevenProgram_at_history e q om N b pre hlen hb
  | succ j ih =>
      simp only [afterProgram, laterStep, eval_maxRows, Finset.toList_toFinset,
        afterLater, applyLater, laterEligible, hlen, true_and]
      congr 1
      · funext c
        apply propext
        simpa only [ih] using laterTests_exact j (afterProgram (data e q om) b j) c
          (primeHistoryLogCoordinates N 6 pre)
      · funext c
        exact laterEndpointA_exact c _
      · exact ih

/-- Exact endpoint, not an approximation, and not the held-eleven parent. -/
theorem completeProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : ℚ)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = (b : ℝ)) :
    (completeProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      currentSixthExponent e q om N pre :=
  afterProgram_at_history e q om N b pre hlen hb 8

end
end ImbalancedChen.P4AOriginalCompleteSixthAffinePrograms
