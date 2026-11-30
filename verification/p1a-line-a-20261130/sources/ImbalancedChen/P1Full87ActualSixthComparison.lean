import ImbalancedChen.P1Full87ActualOwnerCoverage

/-! Original Full87 sixth-parent comparison: every actual rank-six
candidate is bounded by the original first-six tent maximum.
No archive-row enumeration, new assumption on saved endpoints, or
identification of the buffered third seed with the ideal cap. -/
namespace ImbalancedChen.P1Full87ActualSixthComparison
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P4AOriginalFull87SourceDictionary (Cell Source comparison)
open P4AOriginalFull87Ownership (subsetSum winner source_nonwinner_tent source_winner_tent)
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1OriginalVariableFourthContinuation (finiteMax_le finiteMax_seed_le)

theorem actual_sixth_mask_le {c : Cell} (N : ℝ) (pre : List ℕ)
    (hlen : pre.length = 8) (hc : Source c (point N 8 pre))
    (mask : ℕ) (hm : mask ∈ Finset.Icc 1 63) :
    v (Certificates.P2OriginalSixthElevenLogSemantics.selectedSum mask
      (primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre))) ≤
      comparison c (point N 8 pre) := by
  have hcoord (j : Fin 6) :
      primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre) j =
        point N 8 pre j.castSucc.castSucc := by
    have hh := primeHistoryLogCoordinates_ancestor N hlen (by decide : 6 ≤ 8) j
    have hj : j.castLE (by decide : 6 ≤ 8) = j.castSucc.castSucc := Fin.ext rfl
    rw [hj] at hh
    simpa only [point,rosserAncestor_self_of_length 8 pre hlen] using hh
  have hsum :
      Certificates.P2OriginalSixthElevenLogSemantics.selectedSum mask
        (primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre)) =
        subsetSum mask (point N 8 pre) := by
    simp only [Certificates.P2OriginalSixthElevenLogSemantics.selectedSum,
      Certificates.P2OriginalSixthElevenLogSemantics.bit,subsetSum,
      P4AOriginalRemainingEighthSources.subsetSum,hcoord]
  rw [hsum]
  by_cases hw : mask = winner c
  · rw [hw,source_winner_tent hc]
  · exact (source_nonwinner_tent hc mask hm hw).le

/-- The exact old fifth seed is the sole remaining comparison
obligation; all saved / eleven / later sixth endpoint suppliers are
already licensed by the very same original first-six tent system. -/
theorem actual_complete6_le_comparison_iff {c : Cell} (d : OriginalData)
    (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ)
    (hlen : pre.length = 8) (hc : Source c (point N 8 pre)) :
    complete6 actualSaved d m N finite (rosserAncestor 6 pre) ≤
      comparison c (point N 8 pre) ↔
    parent5 d m N finite (rosserAncestor 6 pre) ≤
      comparison c (point N 8 pre) := by
  let a := rosserAncestor 6 pre
  let R := comparison c (point N 8 pre)
  have hm (k : ℕ) (hk : k ∈ Finset.Icc 1 63) :
      v (Certificates.P2OriginalSixthElevenLogSemantics.selectedSum k
        (primeHistoryLogCoordinates N 6 a)) ≤ R :=
    actual_sixth_mask_le N pre hlen hc k hk
  constructor
  · intro H
    have hs : parent5 d m N finite a ≤ savedCap actualSaved d m N finite a := by
      unfold savedCap
      exact finiteMax_seed_le _ _ _ _
    have hbase : savedCap actualSaved d m N finite a ≤
        afterLater actualSaved d m N finite a 0 := by
      change _ ≤ elevenCap d m N finite a _
      unfold elevenCap
      exact finiteMax_seed_le _ _ _ _
    have hmono : ∀ k, afterLater actualSaved d m N finite a 0 ≤
        afterLater actualSaved d m N finite a k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        apply ih.trans
        change _ ≤ applyLater k N _ a
        unfold applyLater
        exact finiteMax_seed_le _ _ _ _
    exact hs.trans (hbase.trans ((hmono 8).trans H))
  · intro hp
    have hs : savedCap actualSaved d m N finite a ≤ R := by
      unfold savedCap
      apply finiteMax_le
      · exact hp
      · intro i _ hi
        exact hm (P4AOriginalSavedSixthArchive.selectedMask i)
          (P4AOriginalSavedSixthArchive.source_mask_range i _ hi.2.1)
    have hbase : afterLater actualSaved d m N finite a 0 ≤ R := by
      change elevenCap d m N finite a _ ≤ R
      unfold elevenCap
      apply finiteMax_le
      · exact hs
      · intro s _ he
        have hphys := he.2.1
        have htent : Certificates.P2OriginalSixthElevenLogSemantics.newCap s
            (primeHistoryLogCoordinates N 6 a) <
            v (Certificates.P2OriginalSixthElevenLogSemantics.selectedSum s.selectedMask
              (primeHistoryLogCoordinates N 6 a)) := by
          rw [v_eq_min]
          apply lt_min
          · exact hphys.selectedAscending
          · dsimp only [C]
            linarith only [hphys.selectedDescending]
        exact htent.le.trans (hm s.selectedMask (by cases s <;> decide))
    have hrec : ∀ k, afterLater actualSaved d m N finite a k ≤ R := by
      intro k
      induction k with
      | zero => exact hbase
      | succ k ih =>
        change applyLater k N _ a ≤ R
        unfold applyLater
        apply finiteMax_le
        · exact ih
        · intro s _ he
          exact (P4AOriginalSixthLaterSemantics.source_endpoint_lt_selected_tent s _
            he.2.2.1).le.trans
            (hm (P4AOriginalSixthLaterLiteral.mask s)
              (P4AOriginalSixthLaterSemantics.original_mask_range s))
    exact hrec 8

/-- Combine the actual sixth parent comparison with the certified
rounded eighth cap: the switch increases the actual inherited level.
The old fifth bound is not asserted by this theorem. -/
theorem selected_actual_sixth_lt_finite_eighth (d : OriginalData)
    (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ)
    (hlen : pre.length = 8) {delta : ℝ} (hd : 0 < delta)
    {n : ℕ} (hn : 4 * P4AOriginalFull87HistoryCore.width n < delta)
    {a : ℚ} (ha : P1Full87ActualFiniteEighth.selectedCap delta n N pre = some a)
    (hparent : ∀ c : Cell, Source c (point N 8 pre) →
      parent5 d m N finite (rosserAncestor 6 pre) ≤ comparison c (point N 8 pre)) :
    complete6 actualSaved d m N finite (rosserAncestor 6 pre) + delta/2 < (a : ℝ) := by
  obtain ⟨c,_,_,hc,_,_,hgap,_⟩ :=
    P1Full87ActualFiniteEighth.selectedCap_licensed hd hn ha
  have h6 := (actual_complete6_le_comparison_iff d m N finite pre hlen hc).mpr (hparent c hc)
  linarith only [h6,hgap]

end
end ImbalancedChen.P1Full87ActualSixthComparison

