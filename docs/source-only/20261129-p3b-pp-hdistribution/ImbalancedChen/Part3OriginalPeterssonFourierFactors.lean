import ImbalancedChen.Part3OriginalHolomorphicCuspFrames
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Literal vertical mass and Fourier scaling at the original Petersson
weight. The framed coefficient uses the actual native q-expansion. -/
noncomputable section
namespace ImbalancedChen.Part3.OriginalPeterssonPretrace20261112
open Set MeasureTheory

def mass (r m : ℕ) : ℝ :=
  (1 / (4*Real.pi*m))^(2*r-1) * Real.Gamma (2*(r : ℝ)-1)

/-- The vertical integral obtained by unfolding the original unscaled Petersson measure. -/
theorem mass_integral {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    (∫ y : ℝ in Ioi 0, y^(2*r-2) * Real.exp (-(4*Real.pi*m*y))) = mass r m := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : 0 < 2*(r : ℝ)-1 := by linarith only [hr']
  have h1 : (2*(r : ℝ)-1) = ((2*r-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]; push_cast; ring
  have h2 : (2*(r : ℝ)-1)-1 = ((2*r-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2*r)]; push_cast; ring
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi hk (by positivity : 0 < 4*Real.pi*(m:ℝ))
  rw [h2, h1] at hg
  unfold mass
  rw [h1]
  simpa only [Real.rpow_natCast] using hg

end ImbalancedChen.Part3.OriginalPeterssonPretrace20261112

namespace ImbalancedChen.Part3.OriginalPeterssonNormalization20261112
open Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open OriginalHolomorphicCuspFrames20261110 NativeHolomorphicFourierNormalization20261102s
open OriginalPeterssonPretrace20261112 (mass)

def coefficientScale (j m : ℕ) : ℝ :=
  (4*Real.pi)^(j+1)*(Real.sqrt m)^(2*j+1)

theorem frame_qExpansion_eq_scaled_R (N : ℕ) (hN : 0 < N) (j : ℕ) (f : CuspForm (levelGroup N) (2*((j+1 : ℕ) : ℤ)))
    (g : SL(2,ℤ)) {m : ℕ} (hm : 0 < m) :
    (qExpansion 1 (frameForm N hN (j+1) f g)).coeff m =
      (coefficientScale j m : ℂ) * frameR N hN (j+1) f g m := by
  let u : ℝ := Real.sqrt m
  have hu : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hu2 : u^2=(m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hscale : holomorphicScale (j+1) m = ((coefficientScale j m * u : ℝ) : ℂ) := by
    unfold holomorphicScale coefficientScale
    rw [← Complex.ofReal_pow]
    apply congrArg Complex.ofReal
    conv_lhs => rw [← hu2, mul_pow, ← pow_mul]
    change (4*Real.pi)^(j+1)*u^(2*(j+1)) = (4*Real.pi)^(j+1)*u^(2*j+1)*u
    rw [show 2*(j+1)=(2*j+1)+1 by omega, pow_succ]
    ring
  have hC : (coefficientScale j m : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (pow_pos (by positivity) _) (pow_pos hu _)).ne'
  have huC : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [frameR, holomorphicR_eq_qExpansion, hscale, Complex.ofReal_mul]
  change _ = _ * ((u : ℂ) * _ / _)
  field_simp [huC, hC]

theorem normalization_factor {j m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Real.sqrt m / Real.sqrt n)^(2*j+1) * mass (j+1) m *
      (coefficientScale j m * coefficientScale j n) = 4*Real.pi*Real.Gamma (2*(j:ℝ)+1) := by
  let u := Real.sqrt (m:ℝ)
  let v := Real.sqrt (n:ℝ)
  let t := 4*Real.pi
  let d := 2*j+1
  have hu : u≠0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  have hv : v≠0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have ht : t≠0 := (by positivity : 0 < 4*Real.pi).ne'
  have h : t^(j+1)*t^(j+1)=t^d*t := by
    rw [← pow_add, ← pow_succ]
    congr 1
    dsimp [d]
    omega
  have h' : (u^2)^d = u^d*u^d := by rw [← pow_mul, ← pow_add, two_mul]
  have hm' : u^2 = (m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  unfold mass coefficientScale
  rw [show 2*(j+1)-1 = d by dsimp [d]; omega]
  push_cast
  rw [show 2*((j:ℝ)+1)-1=2*(j:ℝ)+1 by ring]
  change (u/v)^d*((1/(t*(m:ℝ)))^d*_) * (t^(j+1)*u^d*(t^(j+1)*v^d)) = t*_
  rw [← hm', div_pow, div_pow, one_pow, mul_pow, h']
  rw [show t^(j+1)*u^d*(t^(j+1)*v^d)=(t^(j+1)*t^(j+1))*(u^d*v^d) by ring, h]
  field_simp [ht,hu,hv]

end ImbalancedChen.Part3.OriginalPeterssonNormalization20261112
end
