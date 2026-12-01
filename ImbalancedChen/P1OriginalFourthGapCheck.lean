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

private def corners : List (Fin 4) := [0, 1, 2, 3]
private def oldPieces : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private theorem allCorners (p : Fin 4 → Bool) :
    corners.all p = true ↔ ∀ j, p j = true := by
  rw [List.all_eq_true]
  refine ⟨fun h j => h j ?_, fun h j _ => h j⟩
  fin_cases j <;> decide

private theorem allOldPieces (p : Fin 6 → Bool) :
    oldPieces.all p = true ↔ ∀ j, p j = true := by
  rw [List.all_eq_true]
  refine ⟨fun h j => h j ?_, fun h j _ => h j⟩
  fin_cases j <;> decide

private theorem anyOldPiece (p : Fin 6 → Bool) :
    oldPieces.any p = true ↔ ∃ j, p j = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    refine ⟨j, ?_, h⟩
    fin_cases j <;> decide

private noncomputable def cube4 (raw : FourthWireRow) : Bool :=
  oldPieces.any fun j =>
    decide (0 < lower4 ((programOldPiece j false).sub sourceCube) raw.lo raw.hi) &&
    decide (0 < lower4 ((programOldPiece j true).sub sourceCube) raw.lo raw.hi)

private theorem cube4_iff (raw : FourthWireRow) :
    cube4 raw = true ↔ 0 < integerOldCubeSlack raw := by
  rw [integerOldCubeSlack_pos_iff]
  simp only [cube4, anyOldPiece, Bool.and_eq_true_iff, decide_eq_true_eq, lower4_eq,
    integerCubeRows, lt_min_iff]

private theorem conditional_decide {p q : Prop} [Decidable p] [Decidable q] :
    (if p then true else decide q) = true ↔ (¬ p → q) := by
  by_cases h : p <;> simp [h]

private noncomputable def gatesForSide (raw : FourthWireRow) (side : Bool) : Bool :=
  let selected := raw.toProducerRow.selected
  let new := sourceTent selected side
  decide (0 < lower4 (new.sub sourceHalfGate) raw.lo raw.hi) &&
    corners.all fun j =>
      decide (0 < lower4 (new.sub (sourceFullGate j)) raw.lo raw.hi) &&
        (if j ∈ selected then true
          else decide (0 < lower4 (new.sub (sourceSelectedGate selected j)) raw.lo raw.hi))

private theorem gatesForSide_iff (raw : FourthWireRow) (side : Bool) :
    gatesForSide raw side = true ↔
      0 < ((sourceTent raw.toProducerRow.selected side).sub sourceHalfGate).lower raw.lo raw.hi ∧
        (∀ j : Fin 4, 0 < ((sourceTent raw.toProducerRow.selected side).sub
          (sourceFullGate j)).lower raw.lo raw.hi) ∧
        (∀ j : Fin 4, j ∉ raw.toProducerRow.selected →
          0 < ((sourceTent raw.toProducerRow.selected side).sub
            (sourceSelectedGate raw.toProducerRow.selected j)).lower raw.lo raw.hi) := by
  simp only [gatesForSide, Bool.and_eq_true_iff, allCorners, lower4_eq, decide_eq_true_eq,
    conditional_decide, forall_and]

private noncomputable def gates4 (raw : FourthWireRow) : Bool :=
  gatesForSide raw false && gatesForSide raw true

private theorem gates4_iff (raw : FourthWireRow) :
    gates4 raw = true ↔ integerGateRows raw := by
  rw [gates4, Bool.and_eq_true_iff, gatesForSide_iff, gatesForSide_iff]
  constructor
  · rintro ⟨hf, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · intro side
      cases side
      · exact hf.1
      · exact ht.1
    · intro side
      cases side
      · exact hf.2.1
      · exact ht.2.1
    · intro side
      cases side
      · exact hf.2.2
      · exact ht.2.2
  · intro h
    exact ⟨⟨h.1 false, h.2.1 false, h.2.2 false⟩,
      ⟨h.1 true, h.2.1 true, h.2.2 true⟩⟩

private noncomputable def upper4 (a : IntegerAffine) (lo hi : Fin 4 → ℕ) : ℤ :=
  -(lower4 (integerNeg a) lo hi)

private theorem upper4_eq (a : IntegerAffine) (lo hi : Fin 4 → ℕ) :
    upper4 a lo hi = integerUpper a lo hi := by
  simp only [upper4, integerUpper, lower4_eq]

private noncomputable def oldResidual4 (raw : FourthWireRow) (j : Fin 6) : ℤ :=
  min (upper4 ((programOldPiece j false).sub sourceSum) raw.lo raw.hi)
      (upper4 ((programOldPiece j true).sub sourceSum) raw.lo raw.hi)

private theorem oldResidual4_eq (raw : FourthWireRow) (j : Fin 6) :
    oldResidual4 raw j = programOldResidualPiece raw j := by
  simp only [oldResidual4, upper4_eq, programOldResidualPiece, commonOldResidualPiece,
    programOldPiece]

private noncomputable def newResidual4 (raw : FourthWireRow) : ℤ :=
  let selected := raw.toProducerRow.selected
  min (upper4 ((sourceTent selected false).sub sourceSum) raw.lo raw.hi)
      (upper4 ((sourceTent selected true).sub sourceSum) raw.lo raw.hi)

private theorem newResidual4_eq (raw : FourthWireRow) :
    newResidual4 raw = integerNewResidualPiece raw := by
  simp only [newResidual4, integerNewResidualPiece, upper4_eq]

private noncomputable def residual4 (raw : FourthWireRow) : Bool :=
  let limit : ℤ := 160 * (raw.lo 3 : ℤ)
  (oldPieces.any fun j => decide (0 < oldResidual4 raw j)) &&
    ((oldPieces.all fun j => decide (oldResidual4 raw j < limit)) &&
      decide (newResidual4 raw < limit))

private theorem residual4_iff (raw : FourthWireRow) :
    residual4 raw = true ↔ integerResidualRows raw := by
  have hpos : (∃ j, 0 < oldResidual4 raw j) ↔ 0 < integerR0 raw := by
    rw [integerR0, Finset.lt_sup'_iff]
    simp [oldResidual4_eq]
  have hupper (limit : ℤ) :
      (∀ j, oldResidual4 raw j < limit) ↔ integerR0 raw < limit := by
    rw [integerR0, Finset.sup'_lt_iff]
    simp [oldResidual4_eq]
  simp only [residual4, Bool.and_eq_true_iff, anyOldPiece, allOldPieces, decide_eq_true_eq,
    hpos, hupper, newResidual4_eq, integerResidualRows, integerR1, max_lt_iff]

/-- The original integer admission criteria with fixed corner and piece
loops for the correlated gap, cube, gates and residual bounds. -/
noncomputable def passesGeometryDirect (raw : FourthWireRow) : Bool :=
  (@decide (integerDomainRows raw) (by unfold integerDomainRows; infer_instance)) &&
    (passes raw && (cube4 raw && (gates4 raw && residual4 raw)))

theorem passesGeometryDirect_eq (raw : FourthWireRow) :
    passesGeometryDirect raw = integerGeometryAccept raw := by
  apply Bool.eq_iff_iff.mpr
  rw [integerGeometryAccept_iff]
  simp only [passesGeometryDirect, Bool.and_eq_true_iff, decide_eq_true_eq, passes_iff,
    cube4_iff, gates4_iff, residual4_iff, integerGeometryRows]

end ImbalancedChen.P1OriginalFourthGapCheck
