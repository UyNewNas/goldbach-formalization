import ImbalancedChen.P1OriginalFourthRowQ80Integer

/-!
Evaluate the original discrete corner average in eight pairs. None of the
six old pieces depends on the fourth coordinate, so the two sibling corners
use the same old maximum.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PairedCorners

open scoped BigOperators
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1OriginalFourthIntegerGapSemantics
open P1OriginalFourthCornerIntegration (Word slot)
open P1OriginalFourthRowGap (atInteger midpoint pick vertex chosenOld cornerUnits)
open P1OriginalFourthRowQ80Integer
  (integerAverage rowUnitsInt floorNumerator floorDenominator rowMeshIndex widthProduct)

private def eval4 (p : IntegerAffine) (x : Fin 4 → ℕ) : ℤ :=
  p.constant + (p.coefficient 0 * (x 0 : ℤ) + p.coefficient 1 * (x 1 : ℤ) +
    p.coefficient 2 * (x 2 : ℤ) + p.coefficient 3 * (x 3 : ℤ))

private theorem eval4_eq (p : IntegerAffine) (x : Fin 4 → ℕ) :
    eval4 p x = atInteger p x := by
  simp only [eval4, atInteger, Fin.sum_univ_four]

private def pick4 (r : FourthWireRow) (j : Fin 6) : Bool :=
  decide (eval4 (sourceOld j true) (midpoint r) < eval4 (sourceOld j false) (midpoint r))

private theorem pick4_eq (r : FourthWireRow) (j : Fin 6) : pick4 r j = pick r j := by
  simp only [pick4, pick, eval4_eq]

private def max6 (f : Fin 6 → ℤ) : ℤ :=
  max (max (max (f 0) (f 1)) (max (f 2) (f 3))) (max (f 4) (f 5))

private theorem max6_eq (f : Fin 6 → ℤ) :
    max6 f = Finset.univ.sup' (show (Finset.univ : Finset (Fin 6)).Nonempty from ⟨0, by simp⟩) f := by
  unfold max6
  apply le_antisymm
  · have h (j : Fin 6) := Finset.le_sup' f (Finset.mem_univ j)
    exact max_le (max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))) (max_le (h 4) (h 5))
  · apply Finset.sup'_le
    intro j _
    fin_cases j <;> simp

private def newCorner (r : FourthWireRow) (w : Word) : ℤ :=
  let x := vertex r w
  min (eval4 (sourceTent r.toProducerRow.selected false) x)
      (eval4 (sourceTent r.toProducerRow.selected true) x)

private def oldCorner (r : FourthWireRow) (w : Word) : ℤ :=
  let x := vertex r w
  max6 (fun j => eval4 (sourceOld j (pick4 r j)) x)

private theorem corner_eq (r : FourthWireRow) (w : Word) :
    cornerUnits r w = newCorner r w - oldCorner r w := by
  simp only [cornerUnits, newCorner, oldCorner, eval4_eq, max6_eq, pick4_eq, chosenOld]
  rfl

private theorem old_fourth_zero (j : Fin 6) (side : Bool) :
    (sourceOld j side).coefficient 3 = 0 := by
  fin_cases j <;> cases side <;> decide

private theorem oldCorner_siblings (r : FourthWireRow) (a b c : Bool) :
    oldCorner r (a, b, c, true) = oldCorner r (a, b, c, false) := by
  unfold oldCorner
  apply congrArg max6
  funext j
  simp [eval4, vertex, slot, old_fourth_zero]
  rfl

private def cornerPair (r : FourthWireRow) (a b c : Bool) : ℤ :=
  newCorner r (a, b, c, false) + newCorner r (a, b, c, true) -
    2 * oldCorner r (a, b, c, false)

private theorem cornerPair_eq (r : FourthWireRow) (a b c : Bool) :
    cornerPair r a b c = cornerUnits r (a, b, c, false) + cornerUnits r (a, b, c, true) := by
  rw [corner_eq, corner_eq, oldCorner_siblings]
  unfold cornerPair
  ring

def pairedAverage (r : FourthWireRow) : ℤ :=
  max (integerDelta r) ((∑ a : Bool, ∑ b : Bool, ∑ c : Bool, cornerPair r a b c) / 16)

theorem pairedAverage_eq (r : FourthWireRow) : pairedAverage r = integerAverage r := by
  have h : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, cornerPair r a b c) = ∑ w : Word, cornerUnits r w := by
    simp only [cornerPair_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  simp only [pairedAverage, integerAverage, h]

def rowUnitsIntPaired (lookup : ℕ → ℕ) (r : FourthWireRow) : ℤ :=
  let common := 16 * 6553600 * widthProduct r * pairedAverage r
  ∑ k, (common * (lookup (rowMeshIndex r k) : ℤ)) / floorDenominator r k

theorem rowUnitsIntPaired_eq (lookup : ℕ → ℕ) (r : FourthWireRow) :
    rowUnitsIntPaired lookup r = rowUnitsInt lookup r := by
  simp only [rowUnitsIntPaired, rowUnitsInt, floorNumerator, pairedAverage_eq]

end ImbalancedChen.P1OriginalFourthQ80PairedCorners
