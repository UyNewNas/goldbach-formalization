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

/-- A missing third source row preserves the actual seed cap. -/
theorem f075_third_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 3 (prefixCode 3 code) e (baselineCap rho) = none) :
    cap3 S (originalLowerSourceTable S m e rho) rho code = baselineCap rho := by
  unfold cap3 checkedCap checkedChoice
  simp only [show (3 : Fin 6).val = 3 from rfl]
  rw [originalLowerSourceTable_third_row]
  simp [lowerSourceRow, hn, CapChoice.freeze]

/-- A missing fourth source row preserves the third cap of the very same
final table. No independent third-rank selection is introduced. -/
theorem f075_fourth_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 4 (prefixCode 4 code) e
      (cap3 S (originalLowerSourceTable S m e rho) rho code) = none) :
    cap4 S (originalLowerSourceTable S m e rho) rho code =
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  unfold cap4 checkedCap checkedChoice
  simp only [show (4 : Fin 6).val = 4 from rfl]
  rw [originalLowerSourceTable_fourth_row]
  simp [lowerSourceRow, hn, CapChoice.freeze]

/-- A missing fifth source row preserves the actual inherited fourth
cap, with all earlier table decisions retained. -/
theorem f075_fifth_inherit_eq (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m)
    (hn : lowerSourceIndex S 5 (prefixCode 5 code) e
      (cap4 S (originalLowerSourceTable S m e rho) rho code) = none) :
    cap5 S (originalLowerSourceTable S m e rho) rho code =
      cap4 S (originalLowerSourceTable S m e rho) rho code := by
  unfold cap5 checkedCap checkedChoice
  simp only [show (5 : Fin 6).val = 5 from rfl]
  rw [originalLowerSourceTable_fifth_row]
  simp [lowerSourceRow, hn, CapChoice.freeze]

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
