import ImbalancedChen.P4AFull87NativeThirdProgramCore
import ImbalancedChen.P1Full87ActualFiniteEighth

/-!
Exact affine-program supplier for the accepted actual raw sixth cap.
The program retains the original third table and both corrected fallback
branches, then the same fourth/fifth rows, 632104 saved sixth rows, eleven
source actions, and nineteen later actions in their eight ordered stages.
Every later comparison reads its actual chronological predecessor.

This identifies the raw native cap used by the accepted compiler reads.
It does not change the frozen tag or assert a changed-mass estimate,
whole-box realization, coefficient factorization, or numerical gain.
-/
namespace ImbalancedChen.P1Full87ActualNativeProgram
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram
open P5OriginalCommonRefinedConstructor (OriginalData lambda3 fallbackSeed)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackSignedTree (cap2 cap3)
open P1HistoricalFifthFiniteFallbackLaterPreservation
  (parent5 savedEligible savedCap elevenEligible elevenCap
    laterEligible applyLater afterLater complete6)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P4AOriginalCompleteSixthAffinePrograms
  (savedEndpoint_exact elevenNewA_exact laterStep laterTests_exact laterEndpointA_exact)
open P4AFull87VariableSeedHistory
  (baseValue liftSeed_exact variableFifthAtSix variableFifthAtSix_at_history
    variableSavedProgram variableSavedTests_exact
    variableElevenProgram variableElevenTests_exact
    variableAfterProgram variableCompleteProgram)
open P4AFull87NativeThirdProgram (native native_exact complete)

/-- The ideal branch has exactly the common third seed, including both
corrected above-mu alternatives. It is independent of the finite mesh. -/
theorem cap3_false (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) :
    cap3 d m N false pre = lambda3 d N pre := by
  simp only [cap3,cap2,lambda3,fallbackSeed,Bool.false_eq_true,if_false,point]
  split_ifs <;> simp

private theorem saved_at_history (d : OriginalData) (m : ℕ) (N : ℝ)
    (b : Program 3) (pre : List ℕ) (hlen : pre.length = 6)
    (hb : lambda3 d N pre = baseValue b N pre) :
    (variableSavedProgram d b).eval (primeHistoryLogCoordinates N 6 pre) =
      savedCap actualSaved d m N false pre := by
  have hf : (variableFifthAtSix d b).eval (primeHistoryLogCoordinates N 6 pre) =
      parent5 d m N false pre := variableFifthAtSix_at_history d b N pre hlen hb
  simp only [variableSavedProgram,eval_maxRows,Finset.toList_toFinset,
    savedCap,savedEligible,hlen,true_and,cap3_false,hb]
  congr 1
  · funext i
    apply propext
    simpa only [P4AOriginalFourthFifthAffinePrograms.Passed,hf,liftSeed_exact 6 (by decide) b N pre hlen] using
      variableSavedTests_exact d b i (primeHistoryLogCoordinates N 6 pre)
  · funext i
    exact savedEndpoint_exact i _

private theorem eleven_at_history (d : OriginalData) (m : ℕ) (N : ℝ)
    (b : Program 3) (pre : List ℕ) (hlen : pre.length = 6)
    (hb : lambda3 d N pre = baseValue b N pre) :
    (variableElevenProgram d b).eval (primeHistoryLogCoordinates N 6 pre) =
      elevenCap d m N false pre (savedCap actualSaved d m N false pre) := by
  have hf : (variableFifthAtSix d b).eval (primeHistoryLogCoordinates N 6 pre) =
      parent5 d m N false pre := variableFifthAtSix_at_history d b N pre hlen hb
  simp only [variableElevenProgram,eval_maxRows,elevenCap,elevenEligible,
    hlen,true_and,saved_at_history d m N b pre hlen hb]
  congr 1
  · ext c
    simp only [List.mem_toFinset]
  · funext c
    apply propext
    simpa only [P4AOriginalFourthFifthAffinePrograms.Passed,hf] using
      variableElevenTests_exact d b c (primeHistoryLogCoordinates N 6 pre)
  · funext c
    exact elevenNewA_exact c _

private theorem after_at_history (d : OriginalData) (m : ℕ) (N : ℝ)
    (b : Program 3) (pre : List ℕ) (hlen : pre.length = 6)
    (hb : lambda3 d N pre = baseValue b N pre) (j : ℕ) :
    (variableAfterProgram d b j).eval (primeHistoryLogCoordinates N 6 pre) =
      afterLater actualSaved d m N false pre j := by
  induction j with
  | zero => exact eleven_at_history d m N b pre hlen hb
  | succ j ih =>
    simp only [variableAfterProgram,laterStep,eval_maxRows,Finset.toList_toFinset,
      afterLater,applyLater,laterEligible,hlen,true_and,ih]
    congr 1
    · funext c
      apply propext
      simpa only [P4AOriginalFourthFifthAffinePrograms.Passed,ih] using
        laterTests_exact j (variableAfterProgram d b j) c
          (primeHistoryLogCoordinates N 6 pre)
    · funext c
      exact laterEndpointA_exact c _

/-- The original finite affine program equals the actual complete sixth
cap at its own history; no rounded predecessor is substituted. -/
theorem complete_at_history (d : OriginalData) (m : ℕ) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 6) (hN : 1 < N)
    (hp : 0 < primeHistoryTuple 3 (rosserAncestor 3 pre) 2) :
    (complete d).eval (primeHistoryLogCoordinates N 6 pre) =
      complete6 actualSaved d m N false pre := by
  have h3 : (rosserAncestor 3 pre).length = 3 := by simp [hlen]
  have hb : lambda3 d N pre = baseValue (native d) N pre :=
    (native_exact d N hN pre h3 hp).symm
  exact after_at_history d m N (native d) pre hlen hb 8

/-- Canonical prime histories supply their own positivity. The identity
holds for every such modulus, with no extra carrier or cutoff premise. -/
theorem complete_on_canonical_six (d : OriginalData) (m : ℕ) (N : ℝ)
    (x : ℕ) (hN : 1 < N) (hr : 6 ≤ x.primeFactorsList.length) :
    (complete d).eval
        (primeHistoryLogCoordinates N 6 (rosserAncestor 6 x.primeFactorsList)) =
      complete6 actualSaved d m N false (rosserAncestor 6 x.primeFactorsList) := by
  have h6 : (rosserAncestor 6 x.primeFactorsList).length = 6 := by
    simp only [rosserAncestor_length,Nat.min_eq_left hr]
  have h3 : (rosserAncestor 3 (rosserAncestor 6 x.primeFactorsList)).length = 3 := by
    simp [h6]
  apply complete_at_history d m N _ h6 hN
  apply primeHistoryTuple_pos h3
  intro p hp
  exact (Nat.prime_of_mem_primeFactorsList
    (List.mem_of_mem_drop (List.mem_of_mem_drop hp))).pos

end
end ImbalancedChen.P1Full87ActualNativeProgram
