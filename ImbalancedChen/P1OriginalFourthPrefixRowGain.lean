import ImbalancedChen.P1OriginalFourthRowQ80Integral
import ImbalancedChen.P1OriginalFourthManifestDirectPrefix

/-!
The four-floor lower bound on each already checked archive row is transported
from the exact packed record, preserving multiplicities and the physical box.
-/
namespace ImbalancedChen.P1OriginalFourthPrefixRowGain

open P1OriginalFourthArchiveWireSource (originalFourthWireRows originalAdmission4)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthIntegerGeometryAdmission (integerGeometryAccept)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthRowQ80Integral (rowUnits limitingRowIntegral original_row_floor)
open P1OriginalFourthManifestDirectGeometry (firstManifest_prefix_admitted)

private theorem producer_injective :
    Function.Injective (fun r : FourthWireRow => r.toProducerRow) := by
  intro x y h
  cases x
  cases y
  simpa only [FourthWireRow.toProducerRow, P2OriginalFourthCapProducerInterface.ProducerRow.mk.injEq,
    FourthWireRow.mk.injEq] using h

theorem checked_prefix_row {n : ℕ} (hn : n ≤ 1500) {row : FourthWireRow}
    (hrow : row ∈ originalFourthWireRows.take n) :
    integerGeometryAccept (toCommonRow row) = true := by
  have hmem := (List.take_sublist_take_left hn).subset hrow
  obtain ⟨witness, _, hsame, hcheck⟩ := firstManifest_prefix_admitted.2 row hmem
  have he : witness = row := producer_injective hsame
  exact he ▸ hcheck

private theorem floor_sum_le (rows : List FourthWireRow)
    (hrows : ∀ r ∈ rows, integerGeometryAccept (toCommonRow r) = true) :
    (((rows.map (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 ≤
      (rows.map (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
      have hthis := original_row_floor (toCommonRow r) (hrows r List.mem_cons_self)
      have hrest := ih (fun p hp => hrows p (List.mem_cons_of_mem r hp))
      simpa only [List.map_cons, List.sum_cons, Int.cast_add, add_div] using add_le_add hthis hrest

/-- The exact saved four-floor sum on each checked prefix is bounded by
the sum of limiting integrals of its actual original half-open boxes. -/
theorem original_prefix_floor_sum_le {n : ℕ} (hn : n ≤ 1500) :
    ((((originalFourthWireRows.take n).map
      (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take n).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  exact floor_sum_le _ (fun _ hr => checked_prefix_row hn hr)

end ImbalancedChen.P1OriginalFourthPrefixRowGain
