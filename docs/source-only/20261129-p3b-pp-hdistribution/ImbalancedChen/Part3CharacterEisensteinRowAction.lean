import ImbalancedChen.Part3NativeAllCuspFrameCovariance
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Actual signed integer character weights and square-level row arithmetic.
The genuine integral conjugate is REUSED from the existing positive-level
degeneracy theorem; no determinant/conjugacy assumption or row permutation
is introduced. The new character calculation works with zero character
values and q=1, and never replaces a signed integer by natAbs.
-/
namespace ImbalancedChen.Part3.CharacterEisensteinRowAction
noncomputable section
open Matrix Matrix.SpecialLinearGroup EisensteinSeries
open scoped MatrixGroups UpperHalfPlane
open Gamma0ActualCuspsSourceOnly Gamma0DegeneracyMapSourceOnly
open PrimitiveEisensteinParameterAnalytic PrimitiveRealEisensteinAutomorphy

/-- Signed integer evaluation through the ACTUAL map Z -> ZMod q. -/
def characterWeight {q : ℕ} (chi : DirichletCharacter ℂ q) (c d : ℤ) : ℂ :=
  chi (c : ZMod q)*chi (d : ZMod q)

def primitiveWeight {q : ℕ} (chi : DirichletCharacter ℂ q) (v : PrimitivePair) : ℂ :=
  characterWeight chi (v.1 0) (v.1 1)

theorem characterWeight_norm_le_one {q : ℕ} (chi : DirichletCharacter ℂ q) (c d : ℤ) :
    ‖characterWeight chi c d‖ ≤ 1 := by
  rw [characterWeight,norm_mul]
  exact (mul_le_mul (chi.norm_le_one (c : ZMod q)) (chi.norm_le_one (d : ZMod q))
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem characterWeight_neg {q : ℕ} (chi : DirichletCharacter ℂ q) (c d : ℤ) :
    characterWeight chi (-c) (-d) = characterWeight chi c d := by
  have hminus : chi (-1 : ZMod q)*chi (-1 : ZMod q) = 1 := by
    rw [← map_mul]
    simp
  have hc : ((-c : ℤ) : ZMod q) = (-1)*(c : ZMod q) := by push_cast; ring
  have hd : ((-d : ℤ) : ZMod q) = (-1)*(d : ZMod q) := by push_cast; ring
  rw [characterWeight,characterWeight,hc,hd,map_mul,map_mul]
  calc
    _ = (chi (-1 : ZMod q)*chi (-1 : ZMod q))*(chi (c : ZMod q)*chi (d : ZMod q)) := by ring
    _ = _ := by rw [hminus,one_mul]

/-- Any actual determinant-one integer matrix diagonal modulo q preserves
chi(c)chi(d). The determinant proves chi(a)chi(d_gamma)=1 directly, so no
nonzero/unit-value division or nontrivial-modulus assumption is used. -/
theorem characterWeight_vecMul {q : ℕ} (chi : DirichletCharacter ℂ q)
    (g : SL(2, ℤ)) (hb : (q : ℤ) ∣ g 0 1) (hc : (q : ℤ) ∣ g 1 0) (v : Fin 2 → ℤ) :
    characterWeight chi ((v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ)) 0)
      ((v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ)) 1) = characterWeight chi (v 0) (v 1) := by
  have hb0 : (g 0 1 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hb
  have hc0 : (g 1 0 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hc
  have hdet : g 0 0*g 1 1-g 0 1*g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have hmod := congrArg (fun t : ℤ => (t : ZMod q)) hdet
  push_cast at hmod
  have hdiag : (g 0 0 : ZMod q)*(g 1 1 : ZMod q) = 1 := by simpa only [hb0,hc0,zero_mul,sub_zero] using hmod
  have hchi : chi (g 0 0 : ZMod q)*chi (g 1 1 : ZMod q) = 1 := by
    simpa only [map_mul,map_one] using congrArg chi hdiag
  simp only [characterWeight,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
    Int.cast_add,Int.cast_mul,hb0,hc0,mul_zero,add_zero,zero_add]
  rw [map_mul,map_mul]
  calc
    _ = (chi (g 0 0 : ZMod q)*chi (g 1 1 : ZMod q))*(chi (v 0 : ZMod q)*chi (v 1 : ZMod q)) := by ring
    _ = _ := by rw [hchi,one_mul]

end
end ImbalancedChen.Part3.CharacterEisensteinRowAction
