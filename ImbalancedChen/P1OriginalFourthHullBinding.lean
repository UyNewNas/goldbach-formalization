import ImbalancedChen.P1OriginalFourthManifestSegments
import ImbalancedChen.P1OriginalFourthHullGeometry

/-!
An indexed hull table pays geometry once per hull. Each position checks only
the selected mask, positive widths and the four coordinate inclusions.
-/
namespace ImbalancedChen.P1OriginalFourthHullBinding

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthManifestSegments
open P1OriginalFourthPackedTable (FourthWireRow decodeWireRows)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthHullGeometry
open P1OriginalFourthIntegerGeometryAdmission (integerGeometryAccept)

structure CheckedHull where
  box : P1OriginalPrefixRowDecodeSoundness.FourthWireRow
  old : Fin 6
  accepted : integerGeometryAccept box = true
  residual : PositiveOldResidualOn box old

private def contains (hull : CheckedHull) (row : FourthWireRow) : Bool :=
  decide (row.mask = hull.box.mask) &&
    ([0, 1, 2, 3] : List (Fin 4)).all fun i =>
      decide (hull.box.lo i ≤ row.lo i) &&
        (decide (row.hi i ≤ hull.box.hi i) && decide (row.lo i < row.hi i))

private theorem contains_sound (hull : CheckedHull) (row : FourthWireRow)
    (hcheck : contains hull row = true) :
    integerGeometryAccept (toCommonRow row) = true := by
  obtain ⟨hmask, hcoords⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoord (i : Fin 4) :
      hull.box.lo i ≤ row.lo i ∧ row.hi i ≤ hull.box.hi i ∧ row.lo i < row.hi i := by
    have hi : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> decide
    have h := List.all_eq_true.mp hcoords i hi
    simpa only [Bool.and_eq_true_iff, decide_eq_true_eq] using h
  exact geometry_of_hull hull.box (toCommonRow row) hull.old
    (of_decide_eq_true hmask) (fun i => (hcoord i).1) (fun i => (hcoord i).2.1)
    (fun i => (hcoord i).2.2) hull.accepted hull.residual

private def checkOwner (hulls : Array CheckedHull) (row : FourthWireRow) :
    Option ℕ → Bool
  | none => true
  | some id => match hulls[id]? with
    | none => false
    | some hull => contains hull row

private theorem checkOwner_sound (hulls : Array CheckedHull) (row : FourthWireRow) (id : ℕ)
    (hcheck : checkOwner hulls row (some id) = true) :
    integerGeometryAccept (toCommonRow row) = true := by
  cases h : hulls[id]? with
  | none => simp [checkOwner, h] at hcheck
  | some hull => exact contains_sound hull row (by simpa [checkOwner, h] using hcheck)

/-- Every input position consumes exactly one owner entry. A missing hull
index fails the check. A deliberately unassigned position carries `none`. -/
def checkBindings (hulls : Array CheckedHull) :
    List FourthWireRow → List (Option ℕ) → Bool
  | [], [] => true
  | row :: rows, owner :: owners => checkOwner hulls row owner && checkBindings hulls rows owners
  | _, _ => false

private theorem checkBindings_length (hulls : Array CheckedHull)
    (rows : List FourthWireRow) (owners : List (Option ℕ))
    (hcheck : checkBindings hulls rows owners = true) :
    owners.length = rows.length := by
  induction rows generalizing owners with
  | nil =>
    cases owners with
    | nil => rfl
    | cons => contradiction
  | cons row rows ih =>
    cases owners with
    | nil => contradiction
    | cons owner owners =>
      have ht := (Bool.and_eq_true_iff.mp hcheck).2
      simp only [List.length_cons, ih owners ht]

private theorem bindingAt_sound (hulls : Array CheckedHull)
    (rows : List FourthWireRow) (owners : List (Option ℕ)) (offset id : ℕ)
    (hcheck : checkBindings hulls rows owners = true)
    (howner : owners[offset]? = some (some id)) :
    ∃ row, rows[offset]? = some row ∧ integerGeometryAccept (toCommonRow row) = true := by
  induction rows generalizing owners offset with
  | nil =>
    cases owners with
    | nil => simp at howner
    | cons => contradiction
  | cons row rows ih =>
    cases owners with
    | nil => contradiction
    | cons owner owners =>
      have h := Bool.and_eq_true_iff.mp hcheck
      cases offset with
      | zero =>
        have he : owner = some id := Option.some.inj howner
        subst owner
        exact ⟨row, rfl, checkOwner_sound hulls row id h.1⟩
      | succ offset => exact ih owners offset h.2 howner

noncomputable def checkArchiveBindings (hulls : Array CheckedHull) (start count : ℕ)
    (owners : List (Option ℕ)) : Bool :=
  match decodeWireRows (archiveBlockBytes start count) with
  | none => false
  | some rows => checkBindings hulls rows owners

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

/-- The certified occurrence stays at its original, zero-based archive position. -/
theorem archiveBinding_sound (hulls : Array CheckedHull) (start count : ℕ)
    (owners : List (Option ℕ)) (offset id : ℕ)
    (hcheck : checkArchiveBindings hulls start count owners = true)
    (howner : owners[offset]? = some (some id)) :
    ∃ row, originalFourthWireRows[start + offset]? = some row ∧
      originalAdmission4 row.toProducerRow := by
  rw [checkArchiveBindings, decode_archiveBlock] at hcheck
  obtain ⟨row, hrow, hpass⟩ :=
    bindingAt_sound hulls ((originalFourthWireRows.drop start).take count)
      owners offset id hcheck howner
  have hlt := (List.getElem?_eq_some_iff.mp hrow).choose
  have hcount : offset < count := hlt.trans_le (List.length_take_le _ _)
  have hrowGlobal : originalFourthWireRows[start + offset]? = some row := by
    rw [← List.getElem?_drop, ← List.getElem?_take_of_lt hcount]
    exact hrow
  exact ⟨row, hrowGlobal, ⟨row, List.mem_of_getElem? hrowGlobal, rfl, hpass⟩⟩

/-- With one concrete ID per row, every occurrence of the validated archive
slice has an accepted original record at its original position. -/
theorem archiveFullBinding_sound (hulls : Array CheckedHull) (start count : ℕ)
    (ids : List ℕ) (hRange : start + count ≤ originalFourthWireRows.length)
    (hcheck : checkArchiveBindings hulls start count (ids.map some) = true) :
    ∀ offset : ℕ, offset < count →
      ∃ id row, ids[offset]? = some id ∧ originalFourthWireRows[start + offset]? = some row ∧
        originalAdmission4 row.toProducerRow := by
  have hrows := hcheck
  rw [checkArchiveBindings, decode_archiveBlock] at hrows
  have hlen := checkBindings_length hulls ((originalFourthWireRows.drop start).take count)
    (ids.map some) hrows
  have hc : count ≤ originalFourthWireRows.length - start := by omega
  rw [List.length_map, List.length_take, List.length_drop, Nat.min_eq_left hc] at hlen
  intro offset hoffset
  have hidx : offset < ids.length := by omega
  let id := ids[offset]
  have hid : ids[offset]? = some id :=
    List.getElem?_eq_some_iff.mpr ⟨hidx, rfl⟩
  have hmap : (ids.map some)[offset]? = some (some id) := by
    simp only [List.getElem?_map, hid, Option.map_some]
  obtain ⟨row, hrow, ha⟩ := archiveBinding_sound hulls start count (ids.map some)
    offset id hcheck hmap
  exact ⟨id, row, hid, hrow, ha⟩

end ImbalancedChen.P1OriginalFourthHullBinding
