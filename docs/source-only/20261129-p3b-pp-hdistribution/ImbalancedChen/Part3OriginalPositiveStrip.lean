import ImbalancedChen.Part3OriginalPositiveStripDensity
import ImbalancedChen.Part3OriginalPositiveStripContour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Strip transport for the original density and the same compact cosine profile. -/
noncomputable section
namespace ImbalancedChen.Part3.OriginalPositiveStrip20261112
open Set Filter MeasureTheory Complex FourierTransform
open scoped BigOperators Topology FourierTransform
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open ActualPositiveCosineProfile20261112 (profile profile_apply)
open OriginalPositiveStripBoundary20261112 (B B_entire strip_bound Q Q_odd bottom top)
open OriginalPositiveStripDensity20261112 (Q_deriv h_jets h_even)
open OriginalPositiveStripContour20261112 (angular wave angular_L1 angular_derivative)
open private h_smooth from ImbalancedChen.Part3OriginalPositiveStripDensity

def hhat (ell : D4→ℤ) (Y : ℝ) (ξ : ℂ) := angular (h ell Y) ξ
def Phat (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) (ξ : ℂ) := angular (profile ell hY) ξ

private theorem Q_diff (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) (w : ℝ) :
    HasDerivAt (Q ell Y) ((Real.pi:ℂ)*h ell Y w) w := by
  have h := Q_deriv ell hY w
  have e : (Real.pi:ℂ)*OriginalPositiveStrip20261112.h ell Y w =
      (Real.sinh w:ℂ)*OriginalPositiveCosineInversion20261112.C ell hY (Real.cosh w) -
        2*OriginalPositiveStripDensity20261112.tail ell Y 1 w := by
    unfold OriginalPositiveStrip20261112.h
    rw [OriginalPositiveStripDensity20261112.h_formula ell hY w]
    field_simp [Real.pi_ne_zero]
  rw [e]
  exact h

private theorem boundary_L1 (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) {ξ : ℂ} (hs : |ξ.im|<1) :
    Integrable (fun x : ℝ => profile ell hY x*wave ξ x) ∧
      Integrable (fun x : ℝ => Q ell Y x*wave ξ x) := by
  obtain ⟨C,hC,e⟩ := strip_bound ell hY
  have hb := angular_L1 (f:=fun x : ℝ => B ell Y x)
    ((B_entire ell hY).continuous.comp Complex.continuous_ofReal) hC
    (fun x => by simpa using e x 0 le_rfl Real.pi_pos.le) hs
  have ht := angular_L1 (f:=fun x : ℝ => B ell Y ((x:ℂ)+Real.pi*I))
    ((B_entire ell hY).continuous.comp (by fun_prop)) hC
    (fun x => e x Real.pi Real.pi_pos.le le_rfl) hs
  constructor
  · apply ((hb.add ht).div_const 2).congr
    exact ae_of_all _ fun x => by
      change (B ell Y (x:ℂ)*wave ξ x + B ell Y ((x:ℂ)+Real.pi*I)*wave ξ x)/2 = _
      rw [bottom ell hY,top ell hY]
      ring
  · apply ((hb.sub ht).div_const (2*I)).congr
    exact ae_of_all _ fun x => by
      change (B ell Y (x:ℂ)*wave ξ x - B ell Y ((x:ℂ)+Real.pi*I)*wave ξ x)/(2*I) = _
      rw [bottom ell hY,top ell hY]
      field_simp [I_ne_zero]
      ring

theorem hhat_L1 (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) {ξ : ℂ} (hs : |ξ.im|<1) :
    Integrable (fun x : ℝ => h ell Y x*wave ξ x) := by
  obtain ⟨K,hK,hb⟩ := h_jets ell hY 0
  exact angular_L1 (h_smooth ell hY).continuous hK (by simpa only [iteratedDeriv_zero] using hb) hs

private theorem quotient_factor {ξ : ℂ} (hs : |ξ.im|<1) :
    let u := (Real.pi:ℂ)*ξ/2
    let E := Complex.exp (-(Real.pi:ℂ)*ξ)
    1+E≠0 ∧ (1-E)/(1+E)=Complex.tanh u := by
  let u := (Real.pi:ℂ)*ξ/2
  have him : |u.im|<Real.pi/2 := by
    have heq : u.im = Real.pi * ξ.im / 2 := by simp [u,Complex.mul_im]
    rw [heq,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_lt_div_of_pos_right
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs Real.pi_pos) (by norm_num)
  have hn : Complex.cosh u≠0 := by
    have hr : 0<(Complex.cosh u).re := by
      rw [←u.re_add_im,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
      simpa [←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_sin,
        Complex.mul_re,Complex.mul_im] using mul_pos (Real.cosh_pos u.re) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him))
    exact fun z => (ne_of_gt hr) (by simp [z])
  let E := Complex.exp (-(Real.pi:ℂ)*ξ)
  have ep : Complex.exp u*Complex.exp (-u)=1 := by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have em : E=Complex.exp (-u)*Complex.exp (-u) := by
    rw [←Complex.exp_add]; dsimp only [E,u]; congr 1; ring
  have hp : 1+E=2*Complex.cosh u*Complex.exp (-u) := by rw [em,Complex.cosh]; linear_combination -ep
  have hminus : 1-E=2*Complex.sinh u*Complex.exp (-u) := by rw [em,Complex.sinh]; linear_combination -ep
  change 1+E≠0 ∧ (1-E)/(1+E)=Complex.tanh u
  rw [hp,hminus,Complex.tanh_eq_sinh_div_cosh]
  exact ⟨by exact mul_ne_zero (mul_ne_zero (by norm_num) hn) (Complex.exp_ne_zero _),
    by field_simp [hn,Complex.exp_ne_zero]⟩

theorem complex_strip (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) {ξ : ℂ} (hs : |ξ.im|<1) :
    hhat ell Y ξ=(ξ/(Real.pi:ℂ))*Complex.tanh ((Real.pi:ℂ)*ξ/2)*Phat ell hY ξ := by
  obtain ⟨C,hC,hB⟩ := strip_bound ell hY
  have S := OriginalPositiveStripContour20261112.horizontal (B_entire ell hY) hC hB hs
  obtain ⟨p,q⟩ := boundary_L1 ell hY hs
  let P0 := Phat ell hY ξ
  let Q0 := angular (Q ell Y) ξ
  let E := Complex.exp (-(Real.pi:ℂ)*ξ)
  have e : P0-I*Q0=E*(P0+I*Q0) := by
    unfold angular at S
    simp_rw [top ell hY,bottom ell hY,sub_mul,add_mul,mul_assoc] at S
    simpa only [P0,Q0,Phat,angular,E,integral_sub p (q.const_mul I),integral_add p (q.const_mul I),
      integral_const_mul] using S
  obtain ⟨hn,hf⟩ := quotient_factor hs
  have d := angular_derivative (Q_diff ell hY) q (by
    simpa only [mul_assoc] using (hhat_L1 ell hY hs).const_mul (Real.pi:ℂ))
  have d' : (Real.pi:ℂ)*hhat ell Y ξ=I*ξ*Q0 := by
    simpa only [angular,hhat,Q0,mul_assoc,integral_const_mul] using d
  change hhat ell Y ξ=ξ/(Real.pi:ℂ)*Complex.tanh ((Real.pi:ℂ)*ξ/2)*P0
  rw [←hf]
  change hhat ell Y ξ=ξ/(Real.pi:ℂ)*((1-E)/(1+E))*P0
  have hnE : 1 + E ≠ 0 := hn
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : hhat ell Y ξ * ((Real.pi:ℂ)*(1+E)) = ξ*(1-E)*P0 := by
    linear_combination (1+E)*d'-ξ*e
  calc
    _ = (ξ*(1-E)*P0)/((Real.pi:ℂ)*(1+E)) := (eq_div_iff (mul_ne_zero hπ hnE)).mpr hm
    _ = _ := by field_simp [hπ,hnE]

theorem zero_mass (ell : D4→ℤ) {Y : ℝ} (hY : 0<Y) : ∫ w : ℝ,h ell Y w=0 := by
  have H := complex_strip ell hY (ξ:=0) (by norm_num)
  simpa [hhat,angular,wave] using H

end ImbalancedChen.Part3.OriginalPositiveStrip20261112
end
