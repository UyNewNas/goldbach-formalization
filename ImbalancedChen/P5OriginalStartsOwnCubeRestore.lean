import ImbalancedChen.P5OriginalStartsRoundingWalls
import ImbalancedChen.ActualFrozenOwnCubeDensity

/-! F075: restore selected OLD fourth exits before their own cube.
Keep the actual post-admission compact start unchanged elsewhere, including
its old fifth gains. No certified bank or analytic limit is asserted. -/
namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention

/-- A fourth history rejected by its incoming cap cannot be rescued by
the existing post-admission trace, regardless of its new cap. -/
theorem old_fourth_exit_not_retained {depth m : ℕ} (P : CapPlan depth m)
    (a b seed : ℝ) (N p : ℕ) (pre : List ℕ) (hlen : pre.length = 3)
    (hgate : (integerTrace P a b seed N pre).cap ≤
      (physicalWord N pre).sum + 3 * coordinate N p) :
    retainEven P a b seed N (p :: pre) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hadm := ((retainEven_cons_iff P a b seed N p pre).mp h).2
  have hc := (even_rank_cube P a b seed N p pre (by omega) (by omega)).mp hadm
  exact (not_lt_of_ge hgate) hc

/-- The original rational positive-volume restoration witness:
the whole box lies beyond every old cap bounded by C3,+, but strictly
inside the new own cube. This is only the gate calculation, not the
whole branch-bank certificate or a density estimate. -/
theorem original_restore_box_cube (t1 t2 t3 t4 C3 : ℝ)
    (h1 : 1399/10000 ≤ t1 ∧ t1 ≤ 1401/10000)
    (h2 : 1299/10000 ≤ t2 ∧ t2 ≤ 1301/10000)
    (h3 : 999/10000 ≤ t3 ∧ t3 ≤ 1001/10000)
    (h4 : 679/10000 ≤ t4 ∧ t4 ≤ 681/10000)
    (hC : C3 ≤ 11401/20000) :
    C3 ≤ t1+t2+t3+3*t4 ∧ t1+t2+t3+3*t4 < 593/1000 ∧
      2 < (593/1000-(t1+t2+t3+t4))/t4 ∧
      (593/1000-(t1+t2+t3+t4))/t4 < 3 := by
  have ht : 0 < t4 := by linarith [h4.1]
  refine ⟨by linarith [h1.1,h2.1,h3.1,h4.1],
    by linarith [h1.2,h2.2,h3.2,h4.2], ?_, ?_⟩
  · apply (lt_div_iff₀ ht).2
    linarith [h1.2,h2.2,h3.2,h4.2]
  · apply (div_lt_iff₀ ht).2
    linarith [h1.1,h2.1,h3.1,h4.1]

/-- A selected fourth slot is restored only when it was an old exit. -/
def restoreFlag (old pick : List ℕ → Bool) (pre : List ℕ) : Bool :=
  pick pre && !old pre

def restoreContinuation (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (positive : Bool) (pre : List ℕ) : Bool :=
  if restoreFlag old pick (rosserAncestor 4 pre) = true then
    frozenParityRosserPolicy true 4 Q positive pre
  else evenFirstExitPolicy old positive pre

/-- Literal raw policy accepted by the existing even-exit compiler. -/
def restoredStartRetain (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (pre : List ℕ) : Bool :=
  if 4 ≤ pre.length then restoreContinuation old pick Q true pre else old pre

theorem restoredStart_policy_eq (old pick : List ℕ → Bool) (Q : List ℕ → ℝ) :
    evenFirstExitPolicy (restoredStartRetain old pick Q) =
      firstExitDepthSplicePolicy 3 (evenFirstExitPolicy old)
        (restoreContinuation old pick Q) := by
  funext positive pre
  cases positive with
  | false =>
      by_cases h : pre.length ≤ 3
      · simp [firstExitDepthSplicePolicy, h]
      · simp [firstExitDepthSplicePolicy, h, restoreContinuation,
          frozenParityRosserPolicy, ancestorFrozenPolicy, ordinaryParityRosserPolicy]
  | true =>
      by_cases h : pre.length ≤ 3
      · have hn : ¬ 4 ≤ pre.length := by omega
        simp [firstExitDepthSplicePolicy, h, restoredStartRetain, hn, evenFirstExitPolicy]
      · have hn : 4 ≤ pre.length := by omega
        simp [firstExitDepthSplicePolicy, h, restoredStartRetain, hn, evenFirstExitPolicy]

private theorem restored_continuation_polynomial
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ) (h : ℕ → ℝ)
    (pre rem : List ℕ) (positive : Bool) (mass : ℝ) (hlen : 4 ≤ pre.length) :
    firstExitRetainedPolynomial (restoreContinuation old pick Q) h pre positive mass rem =
      if restoreFlag old pick (rosserAncestor 4 pre) = true then
        firstExitRetainedPolynomial (frozenParityRosserPolicy true 4 Q)
          h pre positive mass rem
      else firstExitRetainedPolynomial (evenFirstExitPolicy old) h pre positive mass rem := by
  induction rem generalizing pre positive mass with
  | nil => simp [firstExitRetainedPolynomial]
  | cons p ps ih =>
      have hn : 4 ≤ (p :: pre).length := by simp; omega
      have ha := rosserAncestor_cons 4 p pre hlen
      by_cases hf : restoreFlag old pick (rosserAncestor 4 pre) = true
      · simp only [firstExitRetainedPolynomial, restoreContinuation, ha, hf, if_true,
          ih pre positive mass hlen, ih (p :: pre) (!positive) (mass * h p) hn]
      · simp [firstExitRetainedPolynomial, restoreContinuation, ha, hf,
          ih pre positive mass hlen, ih (p :: pre) (!positive) (mass * h p) hn]

private theorem four_even (pre : List ℕ) (hlen : pre.length = 4) :
    evenListLength pre = true := by
  have h := signedTreeCoefficient_evenListLength_eq_negOnePow pre 1
  rw [hlen] at h
  cases he : evenListLength pre
  · norm_num [signedTreeCoefficient, he] at h
  · rfl

/-- Exact actual reciprocal-totient density difference. The selected
old-exit branch had no old continuation; its new contribution is the
positive prefix mass times the literal gated lower Rosser density.
All old fourth/fifth branches not selected for restoration cancel. -/
theorem rawFullStart_restoration_eq
    (N : ℕ) (z : ℝ) (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (hpre : ∀ frontier ∈ firstExitDepthFrontier 3 (evenFirstExitPolicy old)
      (fun p : ℕ => 1 / ((p : ℝ) - 1)) [] true 1 (roughPrimeUniverse N (commonCap N) 0 z),
      ∀ candidate ∈ firstExitNextSelectionCandidates
        (fun p : ℕ => 1 / ((p : ℝ) - 1)) frontier.selectedPrefix frontier.positive
        frontier.mass frontier.remaining,
      restoreFlag old pick candidate.selectedPrefix = true →
      ordinaryRosserPrefixAdmissible true (Q candidate.selectedPrefix) frontier.selectedPrefix) :
    rawFullStart N z (restoredStartRetain old pick Q) - rawFullStart N z old =
      ((firstExitDepthFrontier 3 (evenFirstExitPolicy old)
        (fun p : ℕ => 1 / ((p : ℝ) - 1)) [] true 1 (roughPrimeUniverse N (commonCap N) 0 z)).map
        (fun frontier => ((firstExitNextSelectionCandidates
          (fun p : ℕ => 1 / ((p : ℝ) - 1)) frontier.selectedPrefix frontier.positive
          frontier.mass frontier.remaining).map (fun candidate =>
          if restoreFlag old pick candidate.selectedPrefix = true then
            (candidate.selectedPrefix.map (fun p : ℕ => 1 / ((p : ℝ) - 1))).prod *
            actualOwnCubeGatedMinusDensity N (commonCap N) Q candidate.selectedPrefix
          else 0)).sum)).sum := by
  unfold rawFullStart
  rw [← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity,
    ← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity]
  unfold evenFirstExitRetainedPolynomial
  rw [restoredStart_policy_eq]
  have hsplice := firstExitRetainedPolynomial_ownCubeSplice_root_sub_eq
    3 (evenFirstExitPolicy old) (restoreContinuation old pick Q) (evenFirstExitPolicy old)
    (fun p : ℕ => 1 / ((p : ℝ) - 1)) (roughPrimeUniverse N (commonCap N) 0 z)
  rw [firstExitDepthSplicePolicy_self] at hsplice
  rw [hsplice]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frontier hf
  apply congrArg List.sum
  apply List.map_congr_left
  intro candidate hc
  obtain ⟨hlen, _, _, _, _, hsign, _, _⟩ :=
    actualPrimeNextSelection_geometry 3 (evenFirstExitPolicy old) N (commonCap N) z
      frontier hf candidate hc
  have hlen4 : candidate.selectedPrefix.length = 4 := hlen
  have hpos : candidate.positive = true := hsign.trans (four_even _ hlen4)
  have ha := rosserAncestor_self_of_length 4 candidate.selectedPrefix hlen4
  have hsub := restored_continuation_polynomial old pick Q
    (fun p : ℕ => 1 / ((p : ℝ) - 1)) candidate.selectedPrefix candidate.remaining
    candidate.positive candidate.mass hlen4.ge
  rw [ha] at hsub
  by_cases hs : restoreFlag old pick candidate.selectedPrefix = true
  · have hold : old candidate.selectedPrefix = false := by
      cases ho : old candidate.selectedPrefix <;> simp [restoreFlag, ho] at hs ⊢
    simp only [hs, if_true] at hsub ⊢
    rw [hsub]
    simp only [restoreContinuation, ha, hs, if_true, hpos, evenFirstExitPolicy,
      Bool.not_true, Bool.false_or, hold, Bool.false_eq_true, if_false, sub_zero]
    have h := actual_frozen_lower_four_candidate_density (evenFirstExitPolicy old) Q
      N (commonCap N) z frontier hf candidate hc (hpre frontier hf candidate hc hs)
    simpa only [hpos] using h
  · simp [hs] at hsub ⊢
    rw [hsub]
    simp [restoreContinuation, ha, hs]

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount

