import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReciprocalZModBinding

namespace ImbalancedChen.Part3

/-- The literal non-diagonal reciprocal phase. The two modular inverse
equalities and common-denominator integer equation are reused, rather than
re-proving additive reciprocity separately for each denominator. -/
theorem reciprocal_pair_common_denominator_phase
    (q L B B' : ℕ) [NeZero q] [NeZero L] (t j x y A : ℤ)
    (hqL : q.Coprime L) (hB : B.Coprime q) (hB' : B'.Coprime q)
    (ht : (q : ℤ)*t = 1+(L : ℤ)*j)
    (hx : (B : ℤ)*x = L) (hy : (B' : ℤ)*y = L) :
    ZMod.stdAddChar ((A : ZMod q) * ((B : ZMod q)⁻¹ - (B' : ZMod q)⁻¹)) =
      ZMod.stdAddChar (((-(A*(x-y)) : ℤ) : ZMod L) * (q : ZMod L)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((A*(x-y) : ℤ) : ℂ) /
          ((L : ℂ)*(q : ℂ))) := by
  obtain ⟨hZq,hZL⟩ := reciprocal_pair_common_denominator_zmod
    q L B B' t j x y A hqL hB hB' ht hx hy
  obtain ⟨_,_,_,hInt⟩ := reciprocal_pair_common_denominator_int
    (q : ℤ) (L : ℤ) t j (B : ℤ) (B' : ℤ) x y A ht hx hy
  let C : ℤ := A*(x-y)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hC : (L : ℂ) * ((-(C*j) : ℤ) : ℂ) =
      (C : ℂ) - (q : ℂ)*((C*t : ℤ) : ℂ) := by
    exact_mod_cast hInt
  have hFrac : ((-(C*j) : ℤ) : ℂ)/(q : ℂ) =
      ((-(C*t) : ℤ) : ℂ)/(L : ℂ) + (C : ℂ)/((L : ℂ)*(q : ℂ)) := by
    calc
      _ = ((L : ℂ)*((-(C*j) : ℤ) : ℂ))/((L : ℂ)*(q : ℂ)) := by
        field_simp [hq0,hL0]
      _ = _ := by
        rw [hC]
        push_cast
        field_simp [hq0,hL0]
        ring
  change ZMod.stdAddChar ((A : ZMod q) * ((B : ZMod q)⁻¹ - (B' : ZMod q)⁻¹)) =
      ZMod.stdAddChar (((-C : ℤ) : ZMod L) * (q : ZMod L)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ)))
  rw [hZq, ← hZL, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  congr 1
  change 2 * Real.pi * Complex.I * ((-(C*j) : ℤ) : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((-C*t : ℤ) : ℂ) / (L : ℂ) +
      2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))
  calc
    _ = (2 * Real.pi * Complex.I) * (((-(C*j) : ℤ) : ℂ)/(q : ℂ)) := by ring
    _ = _ := by
      rw [hFrac, show (-C*t : ℤ) = -(C*t) by rw [neg_mul]]
      ring

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase
