import Mathlib.Data.ZMod.Basic
import ReciprocalCommonDenominator

namespace ImbalancedChen.Part3

/-- Cast the already checked common-denominator integer equations to the
actual inverse residues. No field assumption on either composite modulus. -/
theorem reciprocal_pair_common_denominator_zmod
    (q L B B' : ℕ) [NeZero q] [NeZero L] (t j x y A : ℤ)
    (hqL : q.Coprime L) (hB : B.Coprime q) (hB' : B'.Coprime q)
    (ht : (q : ℤ)*t = 1+(L : ℤ)*j)
    (hx : (B : ℤ)*x = L) (hy : (B' : ℤ)*y = L) :
    (A : ZMod q) * ((B : ZMod q)⁻¹ - (B' : ZMod q)⁻¹) =
      ((-(A*(x-y)*j) : ℤ) : ZMod q) ∧
    (t : ZMod L) = (q : ZMod L)⁻¹ := by
  obtain ⟨h1,h2,h3,_⟩ := reciprocal_pair_common_denominator_int
    (q : ℤ) (L : ℤ) t j (B : ℤ) (B' : ℤ) x y A ht hx hy
  have hInv (n : ℕ) (v : ℤ) (hn : n.Coprime q)
      (hv : (n : ZMod q)*(v : ZMod q) = 1) :
      (v : ZMod q) = (n : ZMod q)⁻¹ := by
    have hu := (ZMod.isUnit_iff_coprime n q).2 hn
    apply hu.mul_right_inj.mp
    rw [hv]
    symm
    first
    | exact ZMod.mul_inv_of_unit _ hu
    | exact ZMod.mul_inv_of_unit hu
    | exact?
  have hv1 : (B : ZMod q)*((-(x*j) : ℤ) : ZMod q) = 1 := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one,
      ZMod.natCast_self, zero_mul, sub_zero] using
        congrArg (fun z : ℤ => (z : ZMod q)) h1
  have hv2 : (B' : ZMod q)*((-(y*j) : ℤ) : ZMod q) = 1 := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one,
      ZMod.natCast_self, zero_mul, sub_zero] using
        congrArg (fun z : ℤ => (z : ZMod q)) h2
  refine ⟨?_,?_⟩
  · rw [← hInv B (-(x*j)) hB hv1, ← hInv B' (-(y*j)) hB' hv2]
    simpa only [Int.cast_mul, Int.cast_sub] using
      congrArg (fun z : ℤ => (z : ZMod q)) h3
  · have hu := (ZMod.isUnit_iff_coprime q L).2 hqL
    have hv : (q : ZMod L)*(t : ZMod L) = 1 := by
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, zero_mul, add_zero] using
          congrArg (fun z : ℤ => (z : ZMod L)) ht
    apply hu.mul_right_inj.mp
    rw [hv]
    symm
    first
    | exact ZMod.mul_inv_of_unit _ hu
    | exact ZMod.mul_inv_of_unit hu
    | exact?

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod
