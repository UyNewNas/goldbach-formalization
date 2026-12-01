import ImbalancedChen.P1OriginalFourthRowQ80Integer
import ImbalancedChen.P1OriginalFourthPrefixRowGain

/-!
Exact first-sixteen arithmetic replay on the tracked archive. The aligned
archive bytes bind the concrete packed row literals. Each signed four-floor
calculation reduces independently to avoid large combined kernel reduction.
-/
namespace ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthManifestSegments (archiveBlockBytes decode_archiveBlock)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthRowQ80Integer (rowUnitsInt rowUnitsInt_eq)
open P1OriginalFourthRowQ80Integral (rowUnits limitingRowIntegral)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthPrefixRowGain (checked_prefix_row original_prefix_floor_sum_le)

private def r0 : FourthWireRow :=
  ⟨![14336, 13824, 13568, 13312], ![14848, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : rowUnitsInt stored (toCommonRow r0) = 3454691485213092 := by
  decide +kernel

#print axioms q0

private def r1 : FourthWireRow :=
  ⟨![14336, 13824, 13568, 13440], ![14848, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : rowUnitsInt stored (toCommonRow r1) = 3557888029030292 := by
  decide +kernel

private def r2 : FourthWireRow :=
  ⟨![14336, 14080, 13568, 13056], ![14592, 14336, 13824, 13312], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : rowUnitsInt stored (toCommonRow r2) = 712755137525446 := by
  decide +kernel

private def r3 : FourthWireRow :=
  ⟨![14336, 14080, 13824, 13056], ![14592, 14336, 14080, 13312], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : rowUnitsInt stored (toCommonRow r3) = 1140754890325246 := by
  decide +kernel

private def r4 : FourthWireRow :=
  ⟨![14336, 14080, 13824, 13312], ![14848, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : rowUnitsInt stored (toCommonRow r4) = 2178373882380070 := by
  decide +kernel

private def r5 : FourthWireRow :=
  ⟨![14336, 14080, 13824, 13440], ![14848, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : rowUnitsInt stored (toCommonRow r5) = 2231082571142609 := by
  decide +kernel

private def r6 : FourthWireRow :=
  ⟨![14336, 14080, 13824, 13568], ![14848, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : rowUnitsInt stored (toCommonRow r6) = 2241734140054352 := by
  decide +kernel

private def r7 : FourthWireRow :=
  ⟨![14336, 14080, 13824, 13696], ![14848, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : rowUnitsInt stored (toCommonRow r7) = 2200242687160164 := by
  decide +kernel

#print axioms q7

private def r8 : FourthWireRow :=
  ⟨![14592, 13824, 13568, 13056], ![14848, 14336, 13824, 13120], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : rowUnitsInt stored (toCommonRow r8) = 421988207788928 := by
  decide +kernel

private def r9 : FourthWireRow :=
  ⟨![14592, 13824, 13568, 13120], ![14848, 14336, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : rowUnitsInt stored (toCommonRow r9) = 662199981857565 := by
  decide +kernel

private def r10 : FourthWireRow :=
  ⟨![14592, 13824, 13568, 13184], ![14848, 14336, 13824, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : rowUnitsInt stored (toCommonRow r10) = 1270561226267939 := by
  decide +kernel

private def r11 : FourthWireRow :=
  ⟨![14592, 14080, 13440, 13056], ![14848, 14336, 13568, 13312], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : rowUnitsInt stored (toCommonRow r11) = 243412231927201 := by
  decide +kernel

private def r12 : FourthWireRow :=
  ⟨![14592, 14080, 13824, 12928], ![14848, 14336, 14080, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : rowUnitsInt stored (toCommonRow r12) = 695056604231010 := by
  decide +kernel

private def r13 : FourthWireRow :=
  ⟨![14592, 14080, 13824, 13056], ![14848, 14336, 14080, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : rowUnitsInt stored (toCommonRow r13) = 1624618650138171 := by
  decide +kernel

private def r14 : FourthWireRow :=
  ⟨![14592, 14336, 13568, 12928], ![14848, 14592, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : rowUnitsInt stored (toCommonRow r14) = 533992903749339 := by
  decide +kernel

private def r15 : FourthWireRow :=
  ⟨![14592, 14336, 13568, 13056], ![14848, 14592, 13824, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : rowUnitsInt stored (toCommonRow r15) = 1943468044378217 := by
  decide +kernel

#print axioms q15

private def first16Rows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq :
    encodeRows first16Rows = archiveBlockBytes 0 16 := by
  decide +kernel

private theorem archiveFirst16_eq : first16Rows = originalFourthWireRows.take 16 := by
  have h := decode_archiveBlock 0 16
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  simpa only [List.drop_zero] using Option.some.inj h

def packedRowUnitsInt (r : FourthWireRow) : ℤ :=
  rowUnitsInt stored (toCommonRow r)

/-- Exact integer sum of the four original floors on archive rows 0 through 15. -/
theorem original_first16_units :
    ((originalFourthWireRows.take 16).map packedRowUnitsInt).sum = 25112820673169641 := by
  rw [← archiveFirst16_eq]
  simp only [first16Rows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    packedRowUnitsInt, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]
  norm_num

theorem checked_prefix_units_eq {n : ℕ} (hn : n ≤ 1500) :
    ((originalFourthWireRows.take n).map packedRowUnitsInt).sum =
      ((originalFourthWireRows.take n).map (fun r => rowUnits stored (toCommonRow r))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  exact rowUnitsInt_eq stored (toCommonRow r) (checked_prefix_row hn hr)

/-- Closed lower value on the limiting integrals of the first sixteen true row boxes. -/
theorem original_first16_gain_le :
    (25112820673169641 : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take 16).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  have hn : 16 ≤ (1500 : ℕ) := by decide
  have h := original_prefix_floor_sum_le hn
  rw [← checked_prefix_units_eq hn, original_first16_units] at h
  exact h

end ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves
