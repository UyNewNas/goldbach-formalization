import ImbalancedChen.P4AOriginalCompleteSixthAffineProgramsCore

/-! Shared variable-third affine programs through all six-level chronological actions. The third input remains an actual finite affine program; no rational-value assumption is imposed. -/
namespace ImbalancedChen.P4AFull87VariableSeedHistory
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram
open P4AOriginalFourthFifthAffinePrograms
open P4AOriginalCompleteSixthAffinePrograms
open P1OriginalVariableFourthContinuation (finiteMax producerEligible)
open P5OriginalCommonRefinedConstructor P5OriginalCommonRefinedPreservation
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
def baseValue (b : Program 3) (N : ℝ) (pre : List ℕ) :=
  b.eval (primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre))

private theorem base_anc (b : Program 3) (N : ℝ) (pre : List ℕ) (r : ℕ) (hr : 3 ≤ r) :
    baseValue b N (rosserAncestor r pre) = baseValue b N pre := by
  simp only [baseValue,rosserAncestor_nested 3 r hr]

def liftSeed (k : ℕ) (hk : 3 ≤ k) (b : Program 3) : Program k :=
  b.pull (fun i => i.castLE hk)

theorem liftSeed_exact (k : ℕ) (hk : 3 ≤ k) (b : Program 3) (N : ℝ)
    (pre : List ℕ) (hl : pre.length = k) :
    (liftSeed k hk b).eval (primeHistoryLogCoordinates N k pre) = baseValue b N pre := by
  rw [liftSeed,Program.eval_pull,baseValue]
  congr 1
  funext i
  exact (primeHistoryLogCoordinates_ancestor N hl hk i).symm

def variableFourthProgram (d : OriginalData) (b : Program 3) : Program 4 :=
  maxRows (fourthTests d) (fourthCandidate d) (liftSeed 4 (by decide) b) d.rows4.toList

theorem variableFourthProgram_exact (d : OriginalData) (b : Program 3) (t : Fin 4 → ℝ) :
    (variableFourthProgram d b).eval t =
      finiteMax d.rows4 (fun r => producerEligible d.licensed4 r t)
        (fun r => r.bufferedCandidate (d.e : ℝ) t) ((liftSeed 4 (by decide) b).eval t) := by
  simp only [variableFourthProgram, eval_maxRows, Finset.toList_toFinset]
  congr 1
  · funext r
    exact propext (fourthTests_exact d r t)
  · funext r
    exact fourthCandidate_exact d r t

def variableFifthProgram (d : OriginalData) (b : Program 3) : Program 5 :=
  maxRows (fifthTests d) (fifthCandidate d)
    ((variableFourthProgram d b).pull Fin.castSucc) d.rows5.toList

theorem variableFifthProgram_exact (d : OriginalData) (b : Program 3) (t : Fin 5 → ℝ) :
    (variableFifthProgram d b).eval t =
      finiteMax d.rows5
        (fun r => P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t)
        (fun r => P1OriginalVariableFifthContinuation.candidate (d.e : ℝ) r.selected t)
        ((variableFourthProgram d b).eval (fun i => t i.castSucc)) := by
  simp only [variableFifthProgram, eval_maxRows, Finset.toList_toFinset]
  congr 1
  · funext r
    exact propext (fifthTests_exact d r t)
  · funext r
    exact fifthCandidate_exact d r t
  · exact Program.eval_pull _ _ _

theorem variableFourth_at_history (d : OriginalData) (b : Program 3) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 4) (hb : lambda3 d N pre = baseValue b N pre) :
    (variableFourthProgram d b).eval (primeHistoryLogCoordinates N 4 pre) = exponent4 d N pre := by
  rw [variableFourthProgram_exact, exponent4, if_pos hlen, liftSeed_exact _ _ b N pre hlen,hb]

theorem variableFifth_at_history (d : OriginalData) (b : Program 3) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5) (hb : lambda3 d N pre = baseValue b N pre) :
    (variableFifthProgram d b).eval (primeHistoryLogCoordinates N 5 pre) = exponent5 d N pre := by
  have h4len : (rosserAncestor 4 pre).length = 4 := by simp [hlen]
  have h4b : lambda3 d N (rosserAncestor 4 pre) = baseValue b N (rosserAncestor 4 pre) := by
    rw [P5OriginalCommonRefinedPreservation.lambda3_ancestor d N 4 (by decide), base_anc _ _ _ 4 (by decide), hb]
  have hc : (fun i : Fin 4 => primeHistoryLogCoordinates N 5 pre i.castSucc) =
      primeHistoryLogCoordinates N 4 (rosserAncestor 4 pre) := by
    funext i
    exact (primeHistoryLogCoordinates_ancestor N hlen (by decide : 4 ≤ 5) i).symm
  rw [variableFifthProgram_exact, hc, variableFourth_at_history d b N _ h4len h4b,
    exponent5, if_pos hlen]

def variableFifthAtSix (d : OriginalData) (b : Program 3) : Program 6 :=
  (variableFifthProgram d b).pull Fin.castSucc

def variableSavedTests (d : OriginalData) (b : Program 3) (i : P4AOriginalSavedSixthArchive.Row) : List (Gate 6) :=
  savedSourceTests i ++
  [LT (atom h3A) (liftSeed 6 (by decide) b), LT (atom h5A) (liftSeed 6 (by decide) b),
   LE (variableFifthAtSix d b) (savedOldUpper i)]

def variableSavedProgram (d : OriginalData) (b : Program 3) : Program 6 :=
  maxRows (variableSavedTests d b) savedEndpoint (variableFifthAtSix d b)
    (Finset.univ : Finset P4AOriginalSavedSixthArchive.Row).toList

theorem variableSavedTests_exact (d : OriginalData) (b : Program 3) (i : P4AOriginalSavedSixthArchive.Row) (t : SixPoint) :
    Passed t (variableSavedTests d b i) ↔ P4AOriginalSavedSixthArchive.Source i t ∧
      Certificates.P2OriginalSixthElevenLogSemantics.H3 t < ((liftSeed 6 (by decide) b).eval t) ∧ Certificates.P2OriginalSixthElevenLogSemantics.H5 t < ((liftSeed 6 (by decide) b).eval t) ∧
      (variableFifthAtSix d b).eval t ≤ P4AOriginalSavedSixthArchive.oldUpper i t := by
  simp only [variableSavedTests, passed_append, savedSourceTests_exact, passed_cons, passed_nil,
    holds_LT, holds_LE, Program.eval, eval_h3A, eval_h5A, Affine.eval_const,
    savedOldUpper_exact, and_true]

def variableElevenTests (d : OriginalData) (b : Program 3) (c : ElevenCell) : List (Gate 6) :=
  elevenSourceTests c ++
  [LT (atom h5A) (variableFifthAtSix d b), LE (variableFifthAtSix d b) (atom (elevenOldA c))]

def variableElevenProgram (d : OriginalData) (b : Program 3) : Program 6 :=
  maxRows (variableElevenTests d b) (fun c => atom (elevenNewA c)) (variableSavedProgram d b) Certificates.P2OriginalSixthElevenLogSemantics.allCells

theorem variableElevenTests_exact (d : OriginalData) (b : Program 3) (c : ElevenCell) (t : SixPoint) :
    Passed t (variableElevenTests d b c) ↔ Certificates.P2OriginalSixthElevenLogSemantics.PhysicalCell c t ∧
      Certificates.P2OriginalSixthElevenLogSemantics.H5 t < (variableFifthAtSix d b).eval t ∧ (variableFifthAtSix d b).eval t ≤ Certificates.P2OriginalSixthElevenLogSemantics.oldCap c t := by
  simp only [variableElevenTests, passed_append, elevenSourceTests_exact, passed_cons, passed_nil,
    holds_LT, holds_LE, Program.eval, eval_h5A, elevenOldA_exact, and_true]

def variableAfterProgram (d : OriginalData) (b : Program 3) : ℕ → Program 6
  | 0 => variableElevenProgram d b
  | j + 1 => laterStep j (variableAfterProgram d b j)

def variableCompleteProgram (d : OriginalData) (b : Program 3) : Program 6 := variableAfterProgram d b 8

theorem variableFifthAtSix_at_history (d : OriginalData) (b : Program 3) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 6) (hb : lambda3 d N pre = baseValue b N pre) :
    (variableFifthAtSix d b).eval (primeHistoryLogCoordinates N 6 pre) = actualParent5 d N pre := by
  have h5len : (rosserAncestor 5 pre).length = 5 := by simp [hlen]
  have h5b : lambda3 d N (rosserAncestor 5 pre) = baseValue b N (rosserAncestor 5 pre) := by
    rw [lambda3_ancestor d N 5 (by decide), base_anc _ _ _ 5 (by decide), hb]
  have hc : (fun i : Fin 5 => primeHistoryLogCoordinates N 6 pre i.castSucc) =
      primeHistoryLogCoordinates N 5 (rosserAncestor 5 pre) := by
    funext i
    exact (primeHistoryLogCoordinates_ancestor N hlen (by decide : 5 ≤ 6) i).symm
  rw [variableFifthAtSix, Program.eval_pull, hc, variableFifth_at_history d b N _ h5len h5b]
  rfl

end
end ImbalancedChen.P4AFull87VariableSeedHistory
