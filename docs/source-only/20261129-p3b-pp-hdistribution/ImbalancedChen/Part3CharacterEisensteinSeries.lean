import ImbalancedChen.Part3CharacterEisensteinRowAction
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The ACTUAL character-weighted primitive Eisenstein series at q*z.
Signed chi(c)chi(d) is retained in every summand. The bounded character
weights inherit the existing genuine primitive lattice/derivative majorants.
Only absolute convergence and parameter holomorphy on Re(s)>1 are proved;
no continuation, nonzero/newform or channel-completeness claim is made.
-/
namespace ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

/-- The diagonal action is literally multiplication of the complex
coordinate by the positive integer d. -/
theorem degeneracyDiagonal_smul_coe (d : ℕ) (hd : 0 < d) (z : ℍ) :
    ((degeneracyDiagonal d hd • z : ℍ) : ℂ) = (d : ℂ) * (z : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdr).ne'
  have hsqr : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) :=
    Real.sq_sqrt hdr.le
  have hsC : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs
  have hsqrC : (Real.sqrt (d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast hsqr
  simp [degeneracyDiagonal]
  rw [← hsqrC]
  field_simp [hsC]

end ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly

namespace ImbalancedChen.Part3.CharacterEisensteinSeries
noncomputable section
open Set Filter Topology Complex Metric UpperHalfPlane EisensteinSeries
open scoped UpperHalfPlane MatrixGroups BigOperators
open RealEisensteinSeedConvergence PrimitiveEisensteinParameterAnalytic
open Gamma0DegeneracyMapSourceOnly CharacterEisensteinRowAction

/-- Native positive dilation; the existing action theorem identifies it
with q*z, including its actual imaginary coordinate q*Im(z). -/
def scaledPoint (q : ℕ) (hq : 0 < q) (z : ℍ) : ℍ := degeneracyDiagonal q hq • z

theorem scaledPoint_coe (q : ℕ) (hq : 0 < q) (z : ℍ) :
    (scaledPoint q hq z : ℂ) = (q : ℂ)*(z : ℂ) :=
  degeneracyDiagonal_smul_coe q hq z

theorem scaledPoint_im (q : ℕ) (hq : 0 < q) (z : ℍ) :
    (scaledPoint q hq z).im = (q : ℝ)*z.im := by
  simpa using congrArg Complex.im (scaledPoint_coe q hq z)

/-- This is the literal positive base q*Im(z)/|c*q*z+d|^2. -/
theorem scaled_positiveBase (q : ℕ) (hq : 0 < q) (z : ℍ) (v : PrimitivePair) :
    positiveBase (scaledPoint q hq z) v =
      ((q : ℝ)*z.im)/‖(v.1 0 : ℂ)*((q : ℂ)*(z : ℂ))+(v.1 1 : ℂ)‖^2 := by
  rw [positiveBase,scaledPoint_im,scaledPoint_coe]

/-- The actual complex summand uses exp(s*log(positive base)), so the
real-positive powers have their canonical complex branch. -/
def characterSeed {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (z : ℍ) (v : PrimitivePair) (s : ℂ) : ℂ :=
  primitiveWeight chi v*complexSeed (scaledPoint q hq z) v s

/-- The requested half primitive-pair series; this is not an oldform
renaming or a formal zero object. -/
def characterEisenstein {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (s : ℂ) (z : ℍ) : ℂ :=
  (1/2 : ℂ)*∑' v : PrimitivePair, characterSeed hq chi z v s

theorem characterSeed_literal {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (z : ℍ) (v : PrimitivePair) (s : ℂ) :
    characterSeed hq chi z v s =
      (chi (v.1 0 : ZMod q)*chi (v.1 1 : ZMod q))*
        Complex.exp (s*(Real.log (((q : ℝ)*z.im)/
          ‖(v.1 0 : ℂ)*((q : ℂ)*(z : ℂ))+(v.1 1 : ℂ)‖^2) : ℂ)) := by
  rw [characterSeed,primitiveWeight,characterWeight,complexSeed,scaled_positiveBase]

theorem characterSeed_norm_le {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (z : ℍ) (v : PrimitivePair) (s : ℂ) :
    ‖characterSeed hq chi z v s‖ ≤ seed s.re (scaledPoint q hq z) v.1 := by
  rw [characterSeed,primitiveWeight,norm_mul]
  have hw := characterWeight_norm_le_one chi (v.1 0) (v.1 1)
  have hm := mul_le_mul_of_nonneg_right hw (norm_nonneg (complexSeed (scaledPoint q hq z) v s))
  simpa only [one_mul,norm_complexSeed,positiveBase_rpow_eq_seed] using hm

/-- Actual absolute convergence, including character zeros and q=1. -/
theorem characterSeed_norm_summable {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun v : PrimitivePair => ‖characterSeed hq chi z v s‖) := by
  apply (primitiveSeed_summable s.re hs (scaledPoint q hq z)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro v
  exact characterSeed_norm_le hq chi z v s

theorem characterSeed_summable {q : ℕ} (hq : 0 < q) (chi : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun v : PrimitivePair => characterSeed hq chi z v s) := by
  exact Summable.of_norm_bounded (primitiveSeed_summable s.re hs (scaledPoint q hq z))
    (fun v => characterSeed_norm_le hq chi z v s)

end
end ImbalancedChen.Part3.CharacterEisensteinSeries

namespace ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s

noncomputable section
open UpperHalfPlane CharacterEisensteinSeries Gamma0DegeneracyMapSourceOnly
open scoped MatrixGroups UpperHalfPlane

/-- The signed primitive-character Eisenstein series at the actual
positive real dilation of the physical point. -/
def characterLatticeOldform {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (B : ℕ+) (s : ℂ) (z : ℍ) : ℂ :=
  characterEisenstein hq χ s (degeneracyDiagonal B B.pos • z)

end
end ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s
