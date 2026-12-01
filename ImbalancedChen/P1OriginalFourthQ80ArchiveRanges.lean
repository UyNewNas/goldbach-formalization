import ImbalancedChen.P1OriginalFourthDenseHullAdmission
import ImbalancedChen.P1OriginalFourthQ80SparseLookup
import ImbalancedChen.P1OriginalFourthQ80PairedCorners

/-!
Checked arithmetic leaves attach to an indexed original byte window.
Adjacent leaves preserve every occurrence in the original order, and an
admitted range uses the original limiting integrals.
-/
namespace ImbalancedChen.P1OriginalFourthQ80ArchiveRanges

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthIndexedArchive (archiveBlockBytesIndexed decode_archiveBlockIndexed)
open P1OriginalFourthDenseHullAdmission (AdmitsArchiveRange)
open P1OriginalFourthIntegerGeometryAdmission (integerGeometryAccept)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthRowQ80Integer (rowMeshIndex rowUnitsInt rowUnitsInt_eq)
open P1OriginalFourthQ80SparseLookup (checkSparse sparseLookup rowUnitsInt_sparse_eq)
open P1OriginalFourthQ80PairedCorners (rowUnitsIntPaired rowUnitsIntPaired_eq)
open P1OriginalFourthRowQ80Integral (limitingRowIntegral original_row_floor)

attribute [local irreducible] originalFourthWireRows

noncomputable def rowsAt (start count : ℕ) : List FourthWireRow :=
  (originalFourthWireRows.drop start).take count

def packedUnits (r : FourthWireRow) : ℤ :=
  rowUnitsInt stored (toCommonRow r)

noncomputable def unitsAt (start count : ℕ) : ℤ :=
  ((rowsAt start count).map packedUnits).sum

noncomputable def integralAt (start count : ℕ) : ℝ :=
  ((rowsAt start count).map (fun r => limitingRowIntegral (toCommonRow r))).sum

/-- A leaf computation checks membership of each exact derivative index
before certifying the four-floor sum. -/
def rowCheck (requests : List (ℕ × ℕ)) (r : FourthWireRow) (total : ℤ) : Bool :=
  decide (∀ k : Fin 4, rowMeshIndex (toCommonRow r) k ∈ requests.map Prod.fst) &&
    decide (rowUnitsIntPaired (sparseLookup requests) (toCommonRow r) = total)

theorem rowCheck_sound (requests : List (ℕ × ℕ))
    (hrequests : checkSparse 0 derivativeLowerUnits requests = true)
    (r : FourthWireRow) {total : ℤ} (h : rowCheck requests r total = true) :
    packedUnits r = total := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold packedUnits
  rw [← rowUnitsInt_sparse_eq requests hrequests (toCommonRow r) h.1,
      ← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r)]
  exact h.2

theorem rowsAt_eq_of_encode (start count : ℕ) (rows : List FourthWireRow)
    (h : encodeRows rows = archiveBlockBytesIndexed start count) :
    rows = rowsAt start count := by
  have hh := decode_archiveBlockIndexed start count
  rw [← h, decodeWireRows_encodeRows] at hh
  exact Option.some.inj hh

theorem unitsAt_eq_of_encode (start count : ℕ) (rows : List FourthWireRow) {total : ℤ}
    (h : encodeRows rows = archiveBlockBytesIndexed start count)
    (hs : (rows.map packedUnits).sum = total) : unitsAt start count = total := by
  rw [unitsAt, ← rowsAt_eq_of_encode start count rows h]
  exact hs

/-- Adjacent exact leaves cover their concatenation with the original
start and count, rather than a set union of row values. -/
theorem unitsAt_append (start left right : ℕ) :
    unitsAt start (left + right) = unitsAt start left + unitsAt (start + left) right := by
  unfold unitsAt rowsAt
  rw [List.take_add, List.map_append, List.sum_append, List.drop_drop]

theorem join_units {start left right : ℕ} {x y : ℤ}
    (hl : unitsAt start left = x) (hr : unitsAt (start + left) right = y) :
    unitsAt start (left + right) = x + y := by
  rw [unitsAt_append, hl, hr]

theorem admitsArchiveSubrange {start whole offset count : ℕ}
    (h : AdmitsArchiveRange start whole) (hbound : offset + count ≤ whole) :
    AdmitsArchiveRange (start + offset) count := by
  intro i hi
  obtain ⟨r, hr, had⟩ := h (offset + i) (by omega)
  exact ⟨r, by simpa only [Nat.add_assoc] using hr, had⟩

private theorem producer_injective :
    Function.Injective (fun r : FourthWireRow => r.toProducerRow) := by
  intro x y h
  cases x
  cases y
  simpa only [FourthWireRow.toProducerRow, P2OriginalFourthCapProducerInterface.ProducerRow.mk.injEq,
    FourthWireRow.mk.injEq] using h

theorem checked_range_row {start count : ℕ} (ha : AdmitsArchiveRange start count)
    {r : FourthWireRow} (hr : r ∈ rowsAt start count) : integerGeometryAccept (toCommonRow r) = true := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
  have hic : i < count := hi.trans_le (by simp [rowsAt])
  have hget : (rowsAt start count)[i]? = some r := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  rw [rowsAt, List.getElem?_take_of_lt hic, List.getElem?_drop] at hget
  obtain ⟨row, hrow, ⟨witness, _, hsame, hcheck⟩⟩ := ha i hic
  have hrw : row = r := Option.some.inj (hrow.symm.trans hget)
  have hw : witness = r := (producer_injective hsame).trans hrw
  exact hw ▸ hcheck

private theorem floor_sum_le (rows : List FourthWireRow)
    (hrows : ∀ r ∈ rows, integerGeometryAccept (toCommonRow r) = true) :
    ((rows.map packedUnits).sum : ℝ) / 2^80 ≤
      (rows.map (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
      have hthis : (packedUnits r : ℝ) / 2^80 ≤ limitingRowIntegral (toCommonRow r) := by
        have hc := hrows r List.mem_cons_self
        unfold packedUnits
        rw [rowUnitsInt_eq stored (toCommonRow r) hc]
        exact original_row_floor (toCommonRow r) hc
      have hrest := ih (fun p hp => hrows p (List.mem_cons_of_mem r hp))
      simpa only [List.map_cons, List.sum_cons, Int.cast_add, add_div] using add_le_add hthis hrest

/-- The four checked integer floors give a lower bound on the sum of the
actual limiting integrals of the admitted range. -/
theorem gain_le_of_admitted {start count : ℕ} (ha : AdmitsArchiveRange start count) :
    (unitsAt start count : ℝ) / 2^80 ≤ integralAt start count :=
  floor_sum_le (rowsAt start count) (fun _ h => checked_range_row ha h)

end ImbalancedChen.P1OriginalFourthQ80ArchiveRanges
