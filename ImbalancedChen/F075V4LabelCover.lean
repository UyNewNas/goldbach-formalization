import ImbalancedChen.F075V4JointGateReserve
import ImbalancedChen.P2OriginalLowerWCover

/-!
F075 cover0/coverW: exact coverage of the original finite checked
candidate family, including admission of W from the native whole-box
geometry. All parents and rows are read from the same final source table.
This does not identify every blueprint-valid physical label with a
member of this candidate family, or supply local q0/alpha0 limits.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical
open P2OriginalLowerSelectedCapConstructor (Code prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerWholeBoxBranchSelect
  (SourceForm SelectedBranchData bufferedCap ownPrefixSlots ownSlot)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2PhysicalIncomingPrefixCells (CapChoice)

/-- The actual final table reads the selected label at the literal
incoming cap, for each of the three original chronological ranks. -/
theorem f075_actual_source_row_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (rank : Fin 6) (code : Code m)
    (hrank : rank = 3 ∨ rank = 4 ∨ rank = 5) :
    (originalLowerSourceTable S m e rho).row rank (prefixCode rank.val code) =
      lowerSourceRow S rank (prefixCode rank.val code) e
        (f075SourceIncomingCap S e rho rank code) := by
  rcases hrank with rfl | rfl | rfl
  · exact originalLowerSourceTable_third_row S e rho code
  · exact originalLowerSourceTable_fourth_row S e rho code
  · exact originalLowerSourceTable_fifth_row S e rho code

/-- A selected candidate is read by checkedCap without a second,
possibly incompatible, gate decision. Its checked geometry is exactly
the geometry used in the finite source selection. -/
theorem f075_actual_checkedCap_eq_selected (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (rank : Fin 6) (code : Code m) (k : ℕ)
    (hrank : rank = 3 ∨ rank = 4 ∨ rank = 5)
    (hk : lowerSourceIndex S rank (prefixCode rank.val code) e
      (f075SourceIncomingCap S e rho rank code) = some k) :
    checkedCap S (originalLowerSourceTable S m e rho) rank
      (f075SourceIncomingCap S e rho rank code) code =
        (lowerSourceCap S (prefixCode rank.val code) e k : ℝ) := by
  have hm := (lowerSourceIndex_some S rank (prefixCode rank.val code) e
    (f075SourceIncomingCap S e rho rank code) k hk).1
  have hg : branchGates S rank (f075SourceIncomingCap S e rho rank code)
      (lowerSourceCap S (prefixCode rank.val code) e k : ℝ)
      (prefixCode rank.val code) :=
    (Finset.mem_filter.mp hm).2.2.1
  unfold checkedCap checkedChoice
  rw [f075_actual_source_row_eq S e rho rank code hrank]
  simp only [lowerSourceRow, hk, Option.map_some, if_pos hg, CapChoice.freeze]

/-- Inheritance means the actual checked candidate family is empty,
not that a better legal candidate has been silently dropped. -/
theorem f075_sourceIndex_none_iff (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (code : Code m) (e : ℚ) (parent : ℝ) :
    lowerSourceIndex S rank code e parent = none ↔
      ∀ j : ℕ, j ∉ lowerSourceCandidates S rank code e parent := by
  constructor
  · intro hn j hj
    obtain ⟨k,hk⟩ := lowerSourceIndex_exists S rank code e parent ⟨j,hj⟩
    rw [hn] at hk
    contradiction
  · intro h
    cases hk : lowerSourceIndex S rank code e parent with
    | none => rfl
    | some k =>
      exact False.elim (h k (lowerSourceIndex_some S rank code e parent k hk).1)

/-- Every member of the actual finite source family is dominated by the
literal frozen cap, including ties and unselected labels. -/
theorem f075_actual_checkedCap_covers_candidate (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (rank : Fin 6) (code : Code m) (j : ℕ)
    (hrank : rank = 3 ∨ rank = 4 ∨ rank = 5)
    (hj : j ∈ lowerSourceCandidates S rank (prefixCode rank.val code) e
      (f075SourceIncomingCap S e rho rank code)) :
    (lowerSourceCap S (prefixCode rank.val code) e j : ℝ) ≤
      checkedCap S (originalLowerSourceTable S m e rho) rank
        (f075SourceIncomingCap S e rho rank code) code := by
  obtain ⟨k,hk⟩ := lowerSourceIndex_exists S rank (prefixCode rank.val code) e
    (f075SourceIncomingCap S e rho rank code) ⟨j,hj⟩
  rw [f075_actual_checkedCap_eq_selected S e rho rank code k hrank hk]
  exact_mod_cast (lowerSourceIndex_some S rank (prefixCode rank.val code) e
    (f075SourceIncomingCap S e rho rank code) k hk).2 j hj

/-- For an original tent index, the explicit finite admissibility
tests imply membership in the checked candidate family. The actual
source mask and its endpoints are preserved. -/
theorem f075_tent_candidate_of_checked_gates (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ)
    (hk : k < 32)
    (helig : (rank = 3 ∧ k ∈ ({1,3,5,6,7} : Finset ℕ)) ∨
      (rank = 4 ∧ (3 : Fin 5) ∈ lowerSourceMask k ∧
        ∀ i ∈ lowerSourceMask k, i.val < 4) ∨
      (rank = 5 ∧ (4 : Fin 5) ∈ lowerSourceMask k))
    (hg : branchGates S rank parent (lowerSourceCap S code e k : ℝ) code)
    (hown : strictSquareGates (lowerSourceCap S code e k : ℝ)
      (selectedWord (ownPrefixSlots S rank code (lowerSourceMask k))).sum
      (remainingWord (ownPrefixSlots S rank code (lowerSourceMask k))))
    (hcompact : ∀ i : Fin 5, i.val < rank.val → (code i).1 ≠ none) :
    k ∈ lowerSourceCandidates S rank code e parent := by
  have hne : k ≠ 32 := ne_of_lt hk
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
  exact ⟨by simpa only [lowerSourceEligible, if_neg hne] using
    (And.intro hk helig), hg, by simpa only [if_neg hne] using hown, hcompact⟩

/-- The empty W own-mask retains exactly the incoming physical marks,
rather than introducing new selected slots. -/
private theorem f075_W_ownPrefix_eq (S : CompactStart) {m : ℕ} (code : Code m) :
    ownPrefixSlots S 3 code ∅ = prefixSlots S 3 code := by
  simp [ownPrefixSlots, ownSlot, prefixSlots, upperSlot]

/-- Native W whole-box geometry supplies the actual candidate membership
without assuming W is already selected, or that it beats the tents.
Only its original auxiliary branch, improvement, historical gate and
compact slots are required. -/
theorem f075_W_candidate_of_native_geometry (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (parent : ℝ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (hbetter : parent < (physical S code e : ℝ))
    (hhist : historicalGate S 3 parent code)
    (hcompact : ∀ i : Fin 5, i.val < (3 : Fin 6).val → (code i).1 ≠ none) :
    32 ∈ lowerSourceCandidates S 3 code e parent := by
  let row : SelectedBranchData := ⟨32, SourceForm.wSlot 2, 2⟩
  have hc : lowerSourceCap S code e 32 = physical S code e := by
    change bufferedCap S code (2 * e) row = physical S code e
    exact P2OriginalLowerWCover.W_buffered_row_eq_physical S code e he hW row rfl
  have hg := P2OriginalLowerWCover.W_buffered_row_passes_native_geometry
    S code e he hmesh hW row rfl parent hbetter hhist
  have hg' : branchGates S 3 parent (lowerSourceCap S code e 32 : ℝ) code := by
    rw [hc]
    change branchGates S 3 parent (physical S code e : ℝ) code
    have hh := P2OriginalLowerWCover.W_buffered_row_eq_physical S code e he hW row rfl
    rwa [hh] at hg
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by decide), ?_⟩
  refine ⟨by simp [lowerSourceEligible,hW], hg', ?_, hcompact⟩
  simpa only [if_pos rfl, f075_W_ownPrefix_eq] using hg'.2.2.2.2

/-- The real third cap dominates the literal W cap whenever the
actual prefix passes the native W hypotheses. No assumption that
the winner itself is W is needed. -/
theorem f075_actual_third_cap_covers_native_W (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m <
      (e : ℝ) / 10)
    (hW : auxiliary S (prefixCode 3 code) e = physical S (prefixCode 3 code) e + e)
    (hbetter : baselineCap rho < (physical S (prefixCode 3 code) e : ℝ))
    (hhist : historicalGate S 3 (baselineCap rho) (prefixCode 3 code))
    (hcompact : ∀ i : Fin 5, i.val < (3 : Fin 6).val →
      ((prefixCode 3 code) i).1 ≠ none) :
    (physical S (prefixCode 3 code) e : ℝ) ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  have hm := f075_W_candidate_of_native_geometry S (prefixCode 3 code) e
    (baselineCap rho) he hmesh hW hbetter hhist hcompact
  have h := f075_actual_checkedCap_covers_candidate S e rho 3 code 32
    (Or.inl rfl) hm
  have hc : lowerSourceCap S (prefixCode 3 code) e 32 =
      physical S (prefixCode 3 code) e := by
    change bufferedCap S (prefixCode 3 code) (2*e)
      ⟨32, SourceForm.wSlot 2, 2⟩ = _
    exact P2OriginalLowerWCover.W_buffered_row_eq_physical S
      (prefixCode 3 code) e he hW _ rfl
  rw [hc] at h
  exact h


/-- A fixed original table covers all its checked candidate labels.
The empty-family condition is explicit, so an inherited cap is not
certified as a fresh improvement. -/
def F075CheckedLabelCover (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) : Prop :=
  ∀ (rank : Fin 6) (code : Code m), rank = 3 ∨ rank = 4 ∨ rank = 5 →
    let parent := f075SourceIncomingCap S e rho rank code
    let c := prefixCode rank.val code
    (∀ j ∈ lowerSourceCandidates S rank c e parent,
      (lowerSourceCap S c e j : ℝ) ≤
        checkedCap S (originalLowerSourceTable S m e rho) rank parent code) ∧
    (lowerSourceIndex S rank c e parent = none ↔
      ∀ j : ℕ, j ∉ lowerSourceCandidates S rank c e parent)

theorem f075_actual_checked_label_cover (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) : F075CheckedLabelCover S m e rho := by
  intro rank code hrank
  dsimp only
  exact ⟨fun j hj => f075_actual_checkedCap_covers_candidate S e rho rank code j hrank hj,
    f075_sourceIndex_none_iff S rank (prefixCode rank.val code) e
      (f075SourceIncomingCap S e rho rank code)⟩

/-- W coverage on the actual third prefix, with precisely the native
geometry conditions. The chosen coarse mesh and buffer are not changed. -/
def F075NativeWCover (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : Prop :=
  ∀ code : Code m,
    auxiliary S (prefixCode 3 code) e = physical S (prefixCode 3 code) e + e →
    baselineCap rho < (physical S (prefixCode 3 code) e : ℝ) →
    historicalGate S 3 (baselineCap rho) (prefixCode 3 code) →
    (∀ i : Fin 5, i.val < (3 : Fin 6).val →
      ((prefixCode 3 code) i).1 ≠ none) →
    (physical S (prefixCode 3 code) e : ℝ) ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code

theorem f075_actual_native_W_cover (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m <
      (e : ℝ) / 10) :
    F075NativeWCover S m e rho := by
  intro code hW hbetter hhist hcompact
  exact f075_actual_third_cap_covers_native_W S e rho code
    he hmesh hW hbetter hhist hcompact


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_checkedCap_eq_selected
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceIndex_none_iff
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_checkedCap_covers_candidate
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_W_candidate_of_native_geometry
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_third_cap_covers_native_W

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_checked_label_cover
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_native_W_cover
