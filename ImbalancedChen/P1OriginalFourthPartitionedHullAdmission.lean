import ImbalancedChen.P1OriginalFourthOwnerWords16

/-!
The known bank lengths route an ID before the selected small array is
read. The executable check keeps the banks separate and scans the archive
rows and owner words together once.
-/
namespace ImbalancedChen.P1OriginalFourthPartitionedHullAdmission

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthDenseHullAdmission
open P1OriginalFourthHullBinding
open P1OriginalFourthIndexedArchive (archiveBlockBytesIndexed)
open P1OriginalFourthOwnerWords16
open P1OriginalFourthPackedTable (FourthWireRow decodeWireRows)

open private contains checkOwner from ImbalancedChen.P1OriginalFourthHullBinding

structure HullPartition where
  length : ℕ
  hulls : Array CheckedHull
  length_eq : hulls.size = length

def lookup : List HullPartition → ℕ → Option CheckedHull
  | [], _ => none
  | part :: rest, id =>
    if id < part.length then part.hulls[id]?
    else lookup rest (id - part.length)

def flatten (parts : List HullPartition) : Array CheckedHull :=
  (parts.flatMap fun part => part.hulls.toList).toArray

private theorem lookup_list (parts : List HullPartition) (id : ℕ) :
    lookup parts id = (parts.flatMap fun part => part.hulls.toList)[id]? := by
  induction parts generalizing id with
  | nil => rfl
  | cons part rest ih =>
    simp only [lookup, List.flatMap_cons, List.getElem?_append, Array.length_toList,
      part.length_eq, Array.getElem?_toList, ih]

theorem lookup_eq (parts : List HullPartition) (id : ℕ) :
    lookup parts id = (flatten parts)[id]? := by
  simpa only [flatten, List.getElem?_toArray] using lookup_list parts id

private def checkRow (parts : List HullPartition) (row : FourthWireRow) (id : ℕ) : Bool :=
  match lookup parts id with
  | none => false
  | some hull => contains hull row

private def checkRows (parts : List HullPartition) : List FourthWireRow → List ℕ → Bool
  | [], [] => true
  | row :: rows, id :: ids => checkRow parts row id && checkRows parts rows ids
  | _, _ => false

private theorem checkRows_eq (parts : List HullPartition) :
    ∀ (rows : List FourthWireRow) (ids : List ℕ),
      checkRows parts rows ids = checkBindings (flatten parts) rows (ids.map some)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | row :: rows, id :: ids => by
    rw [checkRows, List.map_cons, checkBindings, checkRows_eq parts rows ids]
    unfold checkRow checkOwner
    rw [lookup_eq]
    rfl

noncomputable def checkIndexedPartitioned16 (parts : List HullPartition)
    (start count : ℕ) (blocks : List (ℕ × ℕ)) : Bool :=
  match decodeOwnerWords16 (packedOwnerIds blocks) with
  | none => false
  | some ids =>
    match decodeWireRows (archiveBlockBytesIndexed start count) with
    | none => false
    | some rows => checkRows parts rows ids

theorem checkIndexedPartitioned16_eq (parts : List HullPartition)
    (start count : ℕ) (blocks : List (ℕ × ℕ)) :
    checkIndexedPartitioned16 parts start count blocks =
      checkIndexedOwnerBlocks16 (flatten parts) start count blocks := by
  cases h : decodeOwnerWords16 (packedOwnerIds blocks) with
  | none => simp [checkIndexedPartitioned16, checkIndexedOwnerBlocks16, h]
  | some ids =>
    cases hrow : decodeWireRows (archiveBlockBytesIndexed start count) with
    | none => simp [checkIndexedPartitioned16, checkIndexedOwnerBlocks16,
        checkDenseArchiveBindingsIndexed, h, hrow]
    | some rows => simp [checkIndexedPartitioned16, checkIndexedOwnerBlocks16,
        checkDenseArchiveBindingsIndexed, h, hrow, checkRows_eq]

theorem admitsIndexedPartitioned16 (parts : List HullPartition)
    (start count : ℕ) (blocks : List (ℕ × ℕ))
    (hRange : start + count ≤ originalFourthWireRows.length)
    (h : checkIndexedPartitioned16 parts start count blocks = true) :
    AdmitsArchiveRange start count := by
  rw [checkIndexedPartitioned16_eq] at h
  exact admitsIndexedOwnerBlocks16 (flatten parts) start count blocks hRange h

end ImbalancedChen.P1OriginalFourthPartitionedHullAdmission
