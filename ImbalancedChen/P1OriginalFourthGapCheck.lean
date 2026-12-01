import ImbalancedChen.P1OriginalFourthIntegerGeometryAdmission

/-!
Evaluate the affine corners and the old-line alternatives directly in the
four-coordinate correlated gap check used by the original fourth archive.
-/
namespace ImbalancedChen.P1OriginalFourthGapCheck

open P1OriginalFourthIntegerGapSemantics
open P1OriginalFourthIntegerCubeGateSemantics
open P1OriginalFourthIntegerGeometryAdmission
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)

private def lowerCorner (c : ℤ) (lo hi : ℕ) : ℤ :=
  if 0 < c then c * (lo : ℤ) else c * (hi : ℤ)

private def lower4 (a : IntegerAffine) (lo hi : Fin 4 → ℕ) : ℤ :=
  a.constant + (lowerCorner (a.coefficient 0) (lo 0) (hi 0) +
    lowerCorner (a.coefficient 1) (lo 1) (hi 1) +
    lowerCorner (a.coefficient 2) (lo 2) (hi 2) +
    lowerCorner (a.coefficient 3) (lo 3) (hi 3))

private theorem lower4_eq (a : IntegerAffine) (lo hi : Fin 4 → ℕ) :
    lower4 a lo hi = a.lower lo hi := by
  simp only [lower4, lowerCorner, IntegerAffine.lower, Fin.sum_univ_four]

private noncomputable def passesPair (raw : FourthWireRow) (j : Fin 6) (side : Bool) : Bool :=
  let next := sourceTent raw.toProducerRow.selected side
  decide (0 < lower4 (next.sub (programOldPiece j false)) raw.lo raw.hi) ||
    decide (0 < lower4 (next.sub (programOldPiece j true)) raw.lo raw.hi)

private theorem passesPair_iff (raw : FourthWireRow) (j : Fin 6) (side : Bool) :
    passesPair raw j side = true ↔
      0 < max (((sourceTent raw.toProducerRow.selected side).sub
        (programOldPiece j false)).lower raw.lo raw.hi)
        (((sourceTent raw.toProducerRow.selected side).sub
          (programOldPiece j true)).lower raw.lo raw.hi) := by
  simp [passesPair, lower4_eq]

/-- These are the same six old pieces and the same two new tent lines
that occur in the frozen source integer delta. -/
noncomputable def passes (raw : FourthWireRow) : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun j =>
    passesPair raw j false && passesPair raw j true

theorem passes_iff (raw : FourthWireRow) : passes raw = true ↔ 0 < integerDelta raw := by
  rw [integerDelta_pos_iff]
  constructor
  · intro h j side
    unfold passes at h
    have hmem : j ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
      fin_cases j <;> decide
    have hp := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h j hmem)
    cases side
    · exact (passesPair_iff raw j false).mp hp.1
    · exact (passesPair_iff raw j true).mp hp.2
  · intro h
    unfold passes
    apply List.all_eq_true.mpr
    intro j _
    exact Bool.and_eq_true_iff.mpr
      ⟨(passesPair_iff raw j false).mpr (h j false), (passesPair_iff raw j true).mpr (h j true)⟩

/-- The full admission test with the direct evaluation of its gap conjunct. -/
noncomputable def passesGeometry (raw : FourthWireRow) : Bool :=
  (@decide (integerDomainRows raw) (by unfold integerDomainRows; infer_instance)) &&
    (passes raw &&
      @decide (0 < integerOldCubeSlack raw ∧ integerGateRows raw ∧ integerResidualRows raw) (by
        unfold integerGateRows integerResidualRows
        infer_instance))

theorem passesGeometry_eq (raw : FourthWireRow) :
    passesGeometry raw = integerGeometryAccept raw := by
  apply Bool.eq_iff_iff.mpr
  rw [integerGeometryAccept_iff]
  simp only [passesGeometry, Bool.and_eq_true_iff, decide_eq_true_eq, passes_iff,
    integerGeometryRows]

end ImbalancedChen.P1OriginalFourthGapCheck
