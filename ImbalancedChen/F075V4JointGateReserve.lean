import ImbalancedChen.F075V4FreshGateMargin
import ImbalancedChen.F075V4RestoreGateReserve

/-!
F075: exact inheritance and a joint fresh/restored reserve. An inherited
row does not give a new cap gain. Its equality is not a strict margin
and is not used to assert the still-open complete cover condition.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical
open P2OriginalLowerSelectedCapConstructor (Code prefixCode)
open P2OriginalLowerCompactStartCapConstructor
open P2PhysicalIncomingPrefixCells (CapChoice)

/-- A literal missing row freezes at the unchanged incoming cap.
Keep the parent opaque; in particular, do not unfold the already
chosen third and fourth caps while rewriting a successor row. -/
private theorem f075_checkedCap_of_none (S : CompactStart) {m : ℕ}
    (table : P2OriginalLowerSelectedCapConstructor.BranchTable m)
    (rank : Fin 6) (parent : ℝ) (code : Code m)
    (h : table.row rank (prefixCode rank.val code) = none) :
    checkedCap S table rank parent code = parent := by
  simp [checkedCap, checkedChoice, h, CapChoice.freeze]

/-- A missing third source row preserves the actual seed cap. -/
theorem f075_third_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 3 (prefixCode 3 code) e (baselineCap rho) = none) :
    cap3 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho := by
  change checkedCap S (originalLowerSourceTable S m e rho) 3
    (baselineCap rho) code = baselineCap rho
  apply f075_checkedCap_of_none
  change (originalLowerSourceTable S m e rho).row 3 (prefixCode 3 code) = none
  rw [originalLowerSourceTable_third_row]
  simp only [lowerSourceRow, hn, Option.map_none]

/-- A missing fourth source row preserves the third cap of the very same
final table. No independent third-rank selection is introduced. -/
theorem f075_fourth_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 4 (prefixCode 4 code) e
      (cap3 S (originalLowerSourceTable S m e rho) rho code) = none) :
    cap4 S (originalLowerSourceTable S m e rho) rho code =
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  change checkedCap S (originalLowerSourceTable S m e rho) 4
    (cap3 S (originalLowerSourceTable S m e rho) rho code) code = cap3 S (originalLowerSourceTable S m e rho) rho code
  apply f075_checkedCap_of_none
  change (originalLowerSourceTable S m e rho).row 4 (prefixCode 4 code) = none
  rw [originalLowerSourceTable_fourth_row]
  simp only [lowerSourceRow, hn, Option.map_none]

/-- A missing fifth source row preserves the actual inherited fourth
cap, with all earlier table decisions retained. -/
theorem f075_fifth_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 5 (prefixCode 5 code) e
      (cap4 S (originalLowerSourceTable S m e rho) rho code) = none) :
    cap5 S (originalLowerSourceTable S m e rho) rho code =
      cap4 S (originalLowerSourceTable S m e rho) rho code := by
  change checkedCap S (originalLowerSourceTable S m e rho) 5
    (cap4 S (originalLowerSourceTable S m e rho) rho code) code = cap4 S (originalLowerSourceTable S m e rho) rho code
  apply f075_checkedCap_of_none
  change (originalLowerSourceTable S m e rho).row 5 (prefixCode 5 code) = none
  rw [originalLowerSourceTable_fifth_row]
  simp only [lowerSourceRow, hn, Option.map_none]

/-- The original padded/noncompact slot cannot introduce a fresh row
at rank three. This consumes the source table's actual missing-slot
lemma, not a new eligibility test. -/
theorem f075_third_inherit_of_missing (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) (i : Fin 5)
    (hi : i.val < 3) (hm : (code i).1 = none) :
    cap3 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho := by
  change checkedCap S (originalLowerSourceTable S m e rho) 3 (baselineCap rho) code = _
  exact f075_checkedCap_of_none S _ 3 _ code
    (originalLowerSourceTable_no_row_of_missing S e rho 3 code i hi hm)

/-- The fourth lookup preserves the actual third cap when a used slot
is noncompact, including the half-open upper endpoint. -/
theorem f075_fourth_inherit_of_missing (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) (i : Fin 5)
    (hi : i.val < 4) (hm : (code i).1 = none) :
    cap4 S (originalLowerSourceTable S m e rho) rho code =
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  change checkedCap S (originalLowerSourceTable S m e rho) 4
    (cap3 S (originalLowerSourceTable S m e rho) rho code) code = _
  exact f075_checkedCap_of_none S _ 4 _ code
    (originalLowerSourceTable_no_row_of_missing S e rho 4 code i hi hm)

/-- The fifth lookup likewise preserves the original fourth cap. No
new square gate or change of selected marks is introduced. -/
theorem f075_fifth_inherit_of_missing (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) (i : Fin 5)
    (hm : (code i).1 = none) :
    cap5 S (originalLowerSourceTable S m e rho) rho code =
      cap4 S (originalLowerSourceTable S m e rho) rho code := by
  change checkedCap S (originalLowerSourceTable S m e rho) 5
    (cap4 S (originalLowerSourceTable S m e rho) rho code) code = _
  exact f075_checkedCap_of_none S _ 5 _ code
    (originalLowerSourceTable_no_row_of_missing S e rho 5 code i i.isLt hm)

/-- Once a genuine used prefix is noncompact, all later checked rows
whose used prefix still contains it inherit. The three equalities keep
the precise original seed and ancestor levels. -/
theorem f075_missing_third_prefix_freezes_chain (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) (i : Fin 5)
    (hi : i.val < 3) (hm : (code i).1 = none) :
    cap3 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho ∧
    cap4 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho ∧
    cap5 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho := by
  have h3 := f075_third_inherit_of_missing S e rho code i hi hm
  have h4 := f075_fourth_inherit_of_missing S e rho code i (by omega) hm
  have h5 := f075_fifth_inherit_of_missing S e rho code i hm
  exact ⟨h3, h4.trans h3, h5.trans (h4.trans h3)⟩

/-- One reserve covers the proved fresh and restored strict gates of the
fixed pair of source tables. The complete cover0/coverW label obligations
and the actual local scale conditions are intentionally not part of it. -/
def F075ActualGateReserve (Sa Sh : CompactStart) (m : ℕ)
    (e : ℚ) (rho d : ℝ) : Prop :=
  F075RestoreGateReserve rho d ∧
  ∀ S : CompactStart, (S = Sa ∨ S = Sh) →
    ∀ (rank : Fin 6) (code : Code m) (k : ℕ),
      lowerSourceIndex S rank (prefixCode rank.val code) e
        (f075SourceIncomingCap S e rho rank code) = some k →
      F075FreshGateMargin S rank (prefixCode rank.val code) e
        (f075SourceIncomingCap S e rho rank code) k d

theorem exists_f075_actual_joint_gate_reserve (Sa Sh : CompactStart)
    (m : ℕ) (e : ℚ) (rho : ℝ)
    (hrest : ∃ d : ℝ, 0 < d ∧ F075RestoreGateReserve rho d) :
    ∃ d : ℝ, 0 < d ∧ F075ActualGateReserve Sa Sh m e rho d := by
  obtain ⟨dr, hdr, hr⟩ := hrest
  obtain ⟨df, hdf, hf⟩ := exists_f075_both_actual_fresh_gate_margin Sa Sh m e rho
  refine ⟨min dr df, lt_min hdr hdf, ?_⟩
  constructor
  · exact f075_restoreGateReserve_mono (min_le_left _ _) hr
  · intro S hS rank code k hk
    exact f075_freshGateMargin_mono S rank _ e _ k (min_le_right _ _)
      (hf S hS rank code k hk)

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_third_inherit_eq
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_fourth_inherit_eq
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_fifth_inherit_eq
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_actual_joint_gate_reserve

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_third_inherit_of_missing
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_fourth_inherit_of_missing
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_fifth_inherit_of_missing
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_missing_third_prefix_freezes_chain
