import ImbalancedChen.P2OriginalSaving19Direct00
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact rational LU certificate for the original cell-00 simplex 0.
Every matrix equality is checked in Lean; the certificate generator is not trusted. -/
namespace ImbalancedChen.P2OriginalSaving19Direct00
open P2OriginalSaving19RowNumerics
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

def rowPerm : Fin 8 → Fin 8 := ![0, 1, 2, 4, 3, 6, 5, 7]
noncomputable def rowEquiv : Fin 8 ≃ Fin 8 := Equiv.ofBijective rowPerm (by
  have hi : ∀ i j : Fin 8, rowPerm i = rowPerm j → i = j := by decide +kernel
  have hs : ∀ j : Fin 8, ∃ i : Fin 8, rowPerm i = j := by decide +kernel
  exact ⟨hi, hs⟩)
def lower : Matrix (Fin 8) (Fin 8) ℚ := !![(1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (4 / 5 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (-4 / 5 : ℚ), (4 / 1 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (-6 / 5 : ℚ), (1 / 1 : ℚ), (1 / 1 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (-1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (1 / 5 : ℚ), (-1 / 1 : ℚ), (-1 / 1 : ℚ), (-1 / 1 : ℚ), (3827533 / 1640229 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (1 / 5 : ℚ), (-1 / 1 : ℚ), (-1 / 1 : ℚ), (-1 / 1 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ), (0 / 1 : ℚ);
  (1 / 5 : ℚ), (-1 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (546743 / 546803 : ℚ), (-546775 / 546803 : ℚ), (1 / 1 : ℚ)]
def upper : Matrix (Fin 8) (Fin 8) ℚ := !![(-5858 / 984375 : ℚ), (-18418567 / 1092000000 : ℚ), (-1327881 / 70000000 : ℚ), (-1327881 / 70000000 : ℚ), (-33446957 / 1743000000 : ℚ), (-31041127 / 1596000000 : ℚ), (-7139269 / 336000000 : ℚ), (-21417863 / 1008000000 : ℚ);
  (0 / 1 : ℚ), (-5108611 / 780000000 : ℚ), (-234349 / 56250000 : ℚ), (-1327881 / 100000000 : ℚ), (-36823049 / 4980000000 : ℚ), (-485131 / 1140000000 : ℚ), (-734259 / 80000000 : ℚ), (-734251 / 80000000 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (-1640269 / 180000000 : ℚ), (1640269 / 60000000 : ℚ), (4921351 / 996000000 : ℚ), (-984107 / 45600000 : ℚ), (21871 / 1920000 : ℚ), (1640269 / 144000000 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (-1640269 / 60000000 : ℚ), (-12575753 / 996000000 : ℚ), (546667 / 114000000 : ℚ), (-182253 / 8000000 : ℚ), (-1640269 / 72000000 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (-546743 / 166000000 : ℚ), (-546743 / 76000000 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (546803 / 76000000 : ℚ), (-21871 / 1920000 : ℚ), (-1640269 / 144000000 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (-546743 / 48000000 : ℚ), (-1640269 / 144000000 : ℚ);
  (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (0 / 1 : ℚ), (-1640269 / 2460613500000 : ℚ)]

private theorem factorization : (edgeOf vertices).submatrix rowEquiv (Equiv.refl (Fin 8)) = lower * upper := by
  have h : ∀ i j : Fin 8, (edgeOf vertices) (rowPerm i) j = (lower * upper) i j := by decide +kernel
  exact Matrix.ext h

private theorem lower_det : lower.det = ∏ i : Fin 8, lower i i := by
  apply Matrix.det_of_lowerTriangular
  intro i j hij
  change i.val < j.val at hij
  have h : ∀ i j : Fin 8, (if i.val < j.val then lower i j else 0) = 0 := by decide +kernel
  simpa only [if_pos hij] using h i j

private theorem upper_det : upper.det = ∏ i : Fin 8, upper i i := by
  apply Matrix.det_of_upperTriangular
  intro i j hij
  change j.val < i.val at hij
  have h : ∀ i j : Fin 8, (if j.val < i.val then upper i j else 0) = 0 := by decide +kernel
  simpa only [if_pos hij] using h i j

theorem row_volume : row.physicalVolume = |(edgeOf vertices).det| / (Nat.factorial 8 : ℚ) := by
  rw [← Matrix.abs_det_submatrix_equiv_equiv rowEquiv (Equiv.refl (Fin 8)) (edgeOf vertices),
    factorization, Matrix.det_mul, lower_det, upper_det]
  decide +kernel

theorem row_data_checks : RowDataChecksFor vertices row := by
  have hv : 0 < row.physicalVolume := by decide +kernel
  have hd : (edgeOf vertices).det ≠ 0 := by
    intro h
    rw [row_volume, h, abs_zero, zero_div] at hv
    exact (lt_irrefl 0) hv
  exact ⟨hd, row_non_det.1, row_non_det.2.1, row_volume, row_non_det.2.2⟩

#print axioms row_volume
#print axioms row_data_checks
end ImbalancedChen.P2OriginalSaving19Direct00
