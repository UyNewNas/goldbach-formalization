import ImbalancedChen.P1OriginalFourthRowQ80Integral
import ImbalancedChen.P1OriginalFourthQ80FloorQuotients

/-!
The exact signed integer implementation of the four saved outward floors.
The physical rational expression and the index used to address the original
derivative table are both preserved on geometrically accepted rows.
-/
namespace ImbalancedChen.P1OriginalFourthRowQ80Integer

open scoped BigOperators
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow fourth_lower fourth_upper)
open P1OriginalFourthIntegerCubeGateSemantics
open P1OriginalFourthIntegerGeometryAdmission
open P1OriginalFourthIntegerGapSemantics (integerDelta)
open P1OriginalFourthRowSubintervals (R0 R1 qBlend argument)
open P1OriginalFourthFourSubintervals (ceilIndex)
open P1OriginalFourthRowGap (cornerMean cornerUnits averageUnits)
open P1OriginalFourthRowQ80Integral (volumeQ productQ unitExpr rowUnits)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthQ80FloorQuotients (meshIndex meshIndex_eq endpointArgument_eq
  cornerMean_eq volumeScale_eq scaledUnit_eq)

/-- Common numerator of a blend endpoint, in units of one fourth of the
original affine scale. -/
def blendNumerator (r : FourthWireRow) (j : ℕ) : ℤ :=
  (4 - (j : ℤ)) * integerR0 r + (j : ℤ) * integerR1 r

def rowMeshIndex (r : FourthWireRow) (k : Fin 4) : ℕ :=
  meshIndex (blendNumerator r (k.val + 1)) (r.lo 3)

def widthProduct (r : FourthWireRow) : ℤ :=
  ∏ i, ((r.hi i : ℤ) - (r.lo i : ℤ))

def upperProduct (r : FourthWireRow) : ℤ :=
  ∏ i, (r.hi i : ℤ)

def integerAverage (r : FourthWireRow) : ℤ :=
  max (integerDelta r) ((∑ w, cornerUnits r w) / 16)

def floorNumerator (lookup : ℕ → ℕ) (r : FourthWireRow) (k : Fin 4) : ℤ :=
  16 * 6553600 * widthProduct r * integerAverage r * (lookup (rowMeshIndex r k) : ℤ)

def floorDenominator (r : FourthWireRow) (k : Fin 4) : ℤ :=
  upperProduct r * blendNumerator r k.val * blendNumerator r (k.val + 1)

/-- Sum all four individual signed floors in original interval order. -/
def rowUnitsInt (lookup : ℕ → ℕ) (r : FourthWireRow) : ℤ :=
  ∑ k, floorNumerator lookup r k / floorDenominator r k

private theorem blend_eq_ratio (r : FourthWireRow) (j : ℕ) :
    qBlend (R0 r) (R1 r) j = (blendNumerator r j : ℚ) / (4 * 6553600) := by
  unfold qBlend R0 R1 blendNumerator
  push_cast
  ring

theorem rowMeshIndex_eq (r : FourthWireRow) (k : Fin 4) (hr : integerGeometryAccept r = true) :
    rowMeshIndex r k = ceilIndex (argument r k) := by
  have hd := ((integerGeometryAccept_iff r).mp hr).1
  have hl : 0 < r.lo 3 := (show 0 < 3072 by decide).trans_le hd.2.2.2.2.1
  have harg : argument r k = (blendNumerator r (k.val + 1) : ℚ) / (128 * (r.lo 3 : ℚ)) := by
    rw [argument, blend_eq_ratio, fourth_lower]
    exact endpointArgument_eq _ _ hl
  rw [rowMeshIndex, meshIndex_eq _ _ hl, ceilIndex, harg]

theorem integerAverage_eq (r : FourthWireRow) : integerAverage r = averageUnits r := by
  unfold integerAverage averageUnits cornerMean
  rw [cornerMean_eq]

private theorem volumeQ_ratio (r : FourthWireRow) :
    volumeQ r = (widthProduct r : ℚ) / (204800 : ℚ)^4 := by
  unfold volumeQ widthProduct
  simpa only [fourth_upper, fourth_lower] using volumeScale_eq r.lo r.hi

private theorem productQ_ratio (r : FourthWireRow) :
    productQ r = (upperProduct r : ℚ) / (204800 : ℚ)^4 := by
  simp only [productQ, upperProduct, fourth_upper, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.cast_prod,
    Int.cast_natCast]

private theorem upperProduct_pos (r : FourthWireRow) (hr : integerGeometryAccept r = true) :
    0 < upperProduct r := by
  have hd := ((integerGeometryAccept_iff r).mp hr).1
  unfold upperProduct
  apply Finset.prod_pos
  intro i _
  exact_mod_cast (show 0 < r.hi i from (Nat.zero_le (r.lo i)).trans_lt (hd.2.2.1 i))

private theorem blendNumerator_pos (r : FourthWireRow) (j : ℕ)
    (hr : integerGeometryAccept r = true) :
    0 < blendNumerator r j := by
  have h0 := ((integerGeometryAccept_iff r).mp hr).2.2.2.2.1
  have h01 : integerR0 r ≤ integerR1 r := le_max_left _ _
  have hm := mul_le_mul_of_nonneg_left h01 (show 0 ≤ (j : ℤ) by positivity)
  unfold blendNumerator
  nlinarith only [h0, hm]

/-- Exactly the saved signed floor for each individual subinterval. -/
theorem floor_eq (lookup : ℕ → ℕ) (r : FourthWireRow) (k : Fin 4)
    (hr : integerGeometryAccept r = true) :
    ⌊unitExpr lookup r k⌋ = floorNumerator lookup r k / floorDenominator r k := by
  have hh := upperProduct_pos r hr
  have ha := blendNumerator_pos r k.val hr
  have hb := blendNumerator_pos r (k.val + 1) hr
  have hd : 0 < floorDenominator r k := mul_pos (mul_pos hh ha) hb
  have hc : ((floorDenominator r k).toNat : ℤ) = floorDenominator r k :=
    Int.toNat_of_nonneg hd.le
  have hcQ : ((floorDenominator r k).toNat : ℚ) = (floorDenominator r k : ℚ) := by
    exact_mod_cast hc
  have he : unitExpr lookup r k =
      (floorNumerator lookup r k : ℚ) / (floorDenominator r k : ℚ) := by
    unfold unitExpr floorNumerator floorDenominator
    rw [volumeQ_ratio, productQ_ratio, ← integerAverage_eq, blend_eq_ratio, blend_eq_ratio,
      rowMeshIndex_eq r k hr]
    exact scaledUnit_eq _ _ _ _ _ _ hh ha hb
  have h := Rat.floor_intCast_div_natCast (floorNumerator lookup r k) (floorDenominator r k).toNat
  rw [hcQ, hc] at h
  rw [he, h]

theorem rowUnitsInt_eq (lookup : ℕ → ℕ) (r : FourthWireRow)
    (hr : integerGeometryAccept r = true) : rowUnitsInt lookup r = rowUnits lookup r := by
  unfold rowUnitsInt rowUnits
  apply Finset.sum_congr rfl
  intro i _
  exact (floor_eq lookup r i hr).symm

/-- Array view of the unchanged verified table for finite certificate checks. -/
def lookupArray : Array ℕ := derivativeLowerUnits.toArray

def lookupStored (j : ℕ) : ℕ := lookupArray[j]?.getD 0

theorem lookupStored_eq : lookupStored = stored := by
  funext j
  simp only [lookupStored, lookupArray, stored, List.getElem?_toArray, List.getD_eq_getElem?_getD]

end ImbalancedChen.P1OriginalFourthRowQ80Integer
