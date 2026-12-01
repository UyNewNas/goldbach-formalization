import ImbalancedChen.P4AFull87VariableSeedHistoryCore
import ImbalancedChen.P4AOriginalCompleteSixthAffinePrograms
import ImbalancedChen.P4AFull87HistoricalChangedSupport

/-! Evaluate the actual complete sixth on every length-six history, including
both corrected fallback seeds. A finite code chooses its true native third
read. The variable third input remains an affine decision program through
all later maxima and guards. No rational-value assumption on lambda3. -/
namespace ImbalancedChen.P4AFull87VariableSeedHistory
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram
open P4AOriginalFourthFifthAffinePrograms
open P4AOriginalCompleteSixthAffinePrograms
open P1OriginalVariableFourthContinuation
open P2OriginalFourthCapProducerInterface
open P5OriginalCommonRefinedConstructor P5OriginalCommonRefinedPreservation
open P4AOriginalCompleteSixthChronology
open P4AOriginalFull87FiniteParentCaps (thirdAlphabet originalSeed_mem)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient

abbrev SeedCode (d : OriginalData) :=
  (thirdAlphabet d.e d.chi d.m : Type) × Bool × Bool

private def originalIndex (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    (thirdAlphabet d.e d.chi d.m : Type) :=
  let h := Finset.mem_image.mp (originalSeed_mem d N pre)
  ⟨Classical.choose h,(Classical.choose_spec h).1⟩

private theorem originalIndex_eq (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    ((originalIndex d N pre).val : ℝ) = originalSeed d N pre :=
  (Classical.choose_spec (Finset.mem_image.mp (originalSeed_mem d N pre))).2

def seedCode (d : OriginalData) (N : ℝ) (pre : List ℕ) : SeedCode d :=
  (originalIndex d N pre,decide (thirdGuard N pre),decide (secondGuard N pre))

def third (d : OriginalData) (code : SeedCode d) : Program 3 :=
  let base := atom (K (code.1.val : ℝ))
  let arg := if code.2.1 then (X 1).add (X 2) else X 1
  let tent := Program.inf (atom (ascending arg)) (atom (descending arg))
  .sup base (if code.2.1 || code.2.2 then tent else base)

theorem seed_exact (d : OriginalData) (N : ℝ) (pre : List ℕ)
    (hl : pre.length = 6) :
    lambda3 d N pre = baseValue (third d (seedCode d N pre)) N pre := by
  let a := rosserAncestor 3 pre
  have hlen : a.length = 3 := by simp [a,hl]
  have hy : primeHistoryLogCoordinates N 3 a 1 =
      primeHistoryLogCoordinates N 2 (rosserAncestor 2 pre) 1 := by
    have h := primeHistoryLogCoordinates_ancestor N hlen (by decide : 2 ≤ 3) (1 : Fin 2)
    simpa only [a, rosserAncestor_nested 2 3 (by decide)] using h.symm
  have hy' : primeHistoryLogCoordinates N 2 (rosserAncestor 2 pre) 1 =
      primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre) 1 := hy.symm
  by_cases ht : thirdGuard N pre <;> by_cases hs : secondGuard N pre <;>
    simp [lambda3,fallbackSeed,baseValue,third,seedCode,ht,hs,Program.eval,
      eval_ascending, eval_descending,VariableEnvelope.v_eq_min,originalIndex_eq,hy']

theorem variableSavedProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : Program 3)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = baseValue b N pre) :
    (variableSavedProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      savedExponent e q om N pre := by
  have hf := variableFifthAtSix_at_history (data e q om) b N pre hlen hb
  simp only [variableSavedProgram, eval_maxRows, Finset.toList_toFinset,
    savedExponent, savedEligible, hlen, true_and, hb]
  congr 1
  · funext i
    apply propext
    simpa only [hf, fifth,liftSeed_exact _ _ b N pre hlen] using variableSavedTests_exact (data e q om) b i
      (primeHistoryLogCoordinates N 6 pre)
  · funext i
    exact savedEndpoint_exact i _
  · exact hf

theorem variableElevenProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : Program 3)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = baseValue b N pre) :
    (variableElevenProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      elevenExponent e q om N pre := by
  have hf := variableFifthAtSix_at_history (data e q om) b N pre hlen hb
  simp only [variableElevenProgram, eval_maxRows, elevenExponent, eligibleSixth,
    hlen, true_and]
  congr 1
  · funext c
    apply propext
    simpa only [hf] using variableElevenTests_exact (data e q om) b c
      (primeHistoryLogCoordinates N 6 pre)
  · funext c
    exact elevenNewA_exact c _
  · exact variableSavedProgram_at_history e q om N b pre hlen hb

theorem variableAfterProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : Program 3)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = baseValue b N pre)
    (j : ℕ) :
    (variableAfterProgram (data e q om) b j).eval (primeHistoryLogCoordinates N 6 pre) =
      afterLater e q om N pre j := by
  induction j with
  | zero => exact variableElevenProgram_at_history e q om N b pre hlen hb
  | succ j ih =>
      simp only [variableAfterProgram, laterStep, eval_maxRows, Finset.toList_toFinset,
        afterLater, applyLater, laterEligible, hlen, true_and]
      congr 1
      · funext c
        apply propext
        simpa only [ih] using laterTests_exact j (variableAfterProgram (data e q om) b j) c
          (primeHistoryLogCoordinates N 6 pre)
      · funext c
        exact laterEndpointA_exact c _
      · exact ih

theorem variableCompleteProgram_at_history (e : ℚ) (q : ℕ) (om N : ℝ) (b : Program 3)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 (data e q om) N pre = baseValue b N pre) :
    (variableCompleteProgram (data e q om) b).eval (primeHistoryLogCoordinates N 6 pre) =
      currentSixthExponent e q om N pre :=
  variableAfterProgram_at_history e q om N b pre hlen hb 8

theorem complete_at_own_six (e : ℚ) (q : ℕ) (om N : ℝ) (pre : List ℕ)
    (hl : pre.length = 6) :
    let d := data e q om
    let b := third d (seedCode d N pre)
    (variableCompleteProgram d b).eval (primeHistoryLogCoordinates N 6 pre) =
      currentSixthExponent e q om N pre :=
  variableCompleteProgram_at_history e q om N _ pre hl (seed_exact _ N pre hl)

end
end ImbalancedChen.P4AFull87VariableSeedHistory
