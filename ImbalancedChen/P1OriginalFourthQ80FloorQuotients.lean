import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ImbalancedChen.P1OriginalFourthQ80FloorQuotients

open scoped BigOperators

def meshIndex (a : ℤ) (lo : ℕ) : ℕ :=
  let d : ℕ := 128 * lo
  (-((-(4096 * (a - 3 * (d : ℤ)))) / (d : ℤ))).toNat


theorem meshIndex_eq (a : ℤ) (lo : ℕ) (hl : 0 < lo) :
    meshIndex a lo = ⌈4096 * ((a : ℚ) / (128 * (lo : ℚ)) - 3)⌉₊ := by
  let d : ℕ := 128 * lo
  let n : ℤ := 4096 * (a - 3 * (d : ℤ))
  have hlQ : (lo : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  have heq : 4096 * ((a : ℚ) / (128 * (lo : ℚ)) - 3) = (n : ℚ) / (d : ℚ) := by
    dsimp [n, d]
    push_cast
    field_simp [hlQ]
  change (-((-n) / (d : ℤ))).toNat = _
  rw [heq, ← Int.ceil_toNat, Rat.ceil_intCast_div_natCast]


theorem scaledUnit_eq (w g h a b : ℤ) (t : ℕ)
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    ((w : ℚ) / 204800^4) * ((g : ℚ) / 6553600) / ((h : ℚ) / 204800^4) *
        (t : ℚ) / (((a : ℚ) / (4 * 6553600)) * ((b : ℚ) / (4 * 6553600))) =
      ((16 * 6553600 * w * g * (t : ℤ) : ℤ) : ℚ) / ((h * a * b : ℤ) : ℚ) := by
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp [h0, a0, b0]
  ring


theorem volumeScale_eq (lo hi : Fin 4 → ℕ) :
    (∏ i, ((hi i : ℚ) / 204800 - (lo i : ℚ) / 204800)) =
    ((∏ i, ((hi i : ℤ) - (lo i : ℤ)) : ℤ) : ℚ) / (204800 : ℚ)^4 := by
  simp only [← sub_div, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Int.cast_prod, Int.cast_sub, Int.cast_natCast]

theorem cornerMean_eq {α : Type} [Fintype α] (v : α → ℤ) :
    (∑ w, v w : ℤ) / (16 : ℤ) = ⌊(∑ w, (v w : ℚ)) / (16 : ℚ)⌋ := by
  rw [← Int.cast_sum]
  change _ = ⌊((∑ w, v w : ℤ) : ℚ) / ((16 : ℕ) : ℚ)⌋
  rw [Rat.floor_intCast_div_natCast]
  norm_num


theorem endpointArgument_eq (a : ℤ) (l : ℕ) (h : 0 < l) :
    ((a : ℚ) / (4 * 6553600)) / ((l : ℚ) / 204800) = (a : ℚ) / (128 * (l : ℚ)) := by
  have hl : (l : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp [hl]
  ring

end ImbalancedChen.P1OriginalFourthQ80FloorQuotients
