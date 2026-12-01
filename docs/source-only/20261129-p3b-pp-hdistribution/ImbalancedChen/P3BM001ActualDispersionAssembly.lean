import ImbalancedChen.P3BM001ActualMeanEstimate
import ImbalancedChen.P3BM001ActualCrossEstimate
import ImbalancedChen.P3BM001ExactProductPayment
import ImbalancedChen.P3BM001PrimitivePrincipalVariance
import ImbalancedChen.P3BM001ActualCauchyDispersion
import ImbalancedChen.P3BM001ActualSquareEstimate
import Batteries.Tactic.OpenPrivate

/-!
# The real Gevrey dispersion error on the actual dyadic carriers

The three separate complex estimates use one common principal mean.
In the real variance this mean cancels with signs one, minus two, and
one. The original principal variance and the two signed Fourier terms
remain explicit.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology FourierTransform SchwartzMap

open private cross_active_factor_product_le from ImbalancedChen.P3BM001ActualCrossNonzero

private abbrev dispersionAssemblyBudget (a : MediumAtom) (j A : ℕ) : ℝ :=
  a.V*a.U^2/(a.Q1*(2 : ℝ)^j*(Real.log a.scale)^A)

private abbrev dispersionAssemblyMain (a : MediumAtom) (j k : ℕ) : ℂ :=
  ((a.V * ∫ t : ℝ, GevreyCutoff.cutoff t : ℝ) : ℂ) *
    mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
      (dyadicCarrier k) a.alpha (actualDispersionLambda a)
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1))

private theorem dispersionAssembly_V_lower (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hsigma : 0 ≤ sigma) (hx : 1 ≤ a.scale) : a.scale^(1/2 : ℝ) ≤ a.V := by
  obtain ⟨hU, hV, _, hQ2, hQ3, _, _, _, _, hsecond, _⟩ := hAdm
  have hu0 := zero_lt_one.trans_le hU
  have hv0 := zero_le_one.trans hV
  have hq : 1 ≤ a.Q2 * a.Q3^2 :=
    one_le_mul_of_one_le_of_one_le hQ2 (one_le_pow₀ hQ3)
  have hU2 : a.U^2 ≤ a.scale := by
    calc
      _ ≤ a.U^2 * (a.Q2 * a.Q3^2) := le_mul_of_one_le_right (by positivity) hq
      _ ≤ a.scale^(1-8*sigma) := by simpa only [mul_assoc] using hsecond.le
      _ ≤ a.scale ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = _ := Real.rpow_one a.scale
  have hUV : a.U ≤ a.V := le_of_mul_le_mul_left
    (by simpa only [pow_two, MediumAtom.scale] using hU2) hu0
  have hscale : a.scale ≤ a.V^2 := by
    simpa only [MediumAtom.scale, pow_two] using mul_le_mul_of_nonneg_right hUV hv0
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hscale).trans_eq (Real.sqrt_sq hv0)

private theorem dispersionAssembly_S1_log_budget (B A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 ≤ sigma) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k : ℕ,
        ‖(actualDyadicDispersionS1 a j k GevreyCutoff.cutoff : ℂ) -
          dispersionAssemblyMain a j k‖ ≤ C * dispersionAssemblyBudget a j A := by
  obtain ⟨C, hC, hmean⟩ := actualDyadicDispersionS1_fixedCutoff_mean_bound
  have hs : (fun x : ℝ => Real.log x ^ (52 + A)) =o[atTop]
      (fun x => x^(1/2 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop ((52+A : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp (hs.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, hC, max 2 x1, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro a hAdm hx j k
  let x := a.scale
  let l := Real.log x
  let Y := a.Q1 * (2 : ℝ)^j
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hl : 0 < l := Real.log_pos (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hPay₀ : l^(52 + A) ≤ x^(1/2 : ℝ) := by
    have h := hx1 x ((le_max_right _ _).trans hx)
    change ‖l^(52+A)‖ ≤ (1 : ℝ) * ‖x^(1/2 : ℝ)‖ at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] using h
  have hPay := hPay₀.trans (dispersionAssembly_V_lower a hAdm hsigma (by linarith))
  rw [pow_add] at hPay
  refine (hmean B sigma kappa c0 hsigma a hAdm j k).trans ?_
  change C*a.U^2*l^52/Y ≤ C*(a.V*a.U^2/(Y*l^A))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hY (mul_pos hY (pow_pos hl _))).mpr
  calc
    _ = (C*a.U^2*Y) * (l^52*l^A) := by ring
    _ ≤ (C*a.U^2*Y)*a.V := mul_le_mul_of_nonneg_left hPay (by positivity)
    _ = _ := by ring

private theorem dispersionAssembly_S2_zero (a : MediumAtom) (j k : ℕ)
    (hzero : ∀ d ∈ dyadicCarrier j, ∀ r ∈ dyadicCarrier k, actualDispersionLambda a d r = 0) :
    actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
      dispersionAssemblyMain a j k - (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k = 0 := by
  have hCross : actualDyadicDispersionS2 a j k GevreyCutoff.cutoff = 0 := by
    unfold actualDyadicDispersionS2 dispersionS2
    refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun m _ => ?_
    have hz : deletedXRow a (dyadicCarrier k) (actualDispersionLambda a) q d m = 0 := by
      unfold deletedXRow
      exact sum_eq_zero (fun r hr => by simp only [hzero d hd r hr, zero_mul])
    simp only [hz, zero_mul, mul_zero]
  have hMain : dispersionAssemblyMain a j k = 0 := by
    unfold dispersionAssemblyMain
    rw [show mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
        (dyadicCarrier k) a.alpha (actualDispersionLambda a)
          (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) = 0 by
      unfold mainBlock
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [hzero d hd r hr, mul_zero, zero_mul, sum_const_zero], mul_zero]
  have hE1 : actualDyadicRetainedCrossE1 a j k = 0 := by
    unfold actualDyadicRetainedCrossE1
    apply div_eq_zero_iff.mpr
    left
    unfold E1Finite.retainedS2FixedD
    refine sum_eq_zero fun d hd => sum_eq_zero fun q _ => sum_eq_zero fun n _ =>
      sum_eq_zero fun s _ => sum_eq_zero fun n' _ => sum_eq_zero fun r hr => ?_
    simp [E1Finite.retainedS2Fibre, hzero d hd r hr]
  rw [hCross, hMain, hE1, mul_zero, sub_zero, sub_zero]

private theorem dispersionAssembly_YR_bound (a : MediumAtom) (j k : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0) :
    (a.Q1*(2 : ℝ)^j)*(2 : ℝ)^k ≤ 4*a.scale^(1-9*sigma) := by
  obtain ⟨d, hd, r, hr, hactive⟩ := hOcc
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hbound := cross_active_factor_product_le a d r hAdm.2.2.2.1 hAdm.2.2.2.2.1 hactive
  calc
    _ = a.Q1*((2 : ℝ)^j*(2 : ℝ)^k) := by ring
    _ ≤ a.Q1*((d : ℝ)*r) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hQ)
      exact mul_le_mul (dyadicCarrier_real_bounds hd).1 (dyadicCarrier_real_bounds hr).1
        (by positivity) (Nat.cast_nonneg _)
    _ ≤ a.Q1*(4*a.Q2*a.Q3) := mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hQ)
    _ = 4*(a.Q1*a.Q2*a.Q3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mediumAdmissible_factorProduct_le_scale_pow a hAdm)
      (by norm_num)

private theorem dispersionAssembly_S2_log_budget (B A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k : ℕ,
        ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
          dispersionAssemblyMain a j k - (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
          C * dispersionAssemblyBudget a j A := by
  obtain ⟨C, hC, hc⟩ := actualCross_fixedCutoff_log_saving B A sigma kappa c0 hsigma hc0
  obtain ⟨Ce, hCe, xe, hxe, hCross⟩ := hc sigma hsigma
  have hs : (fun x : ℝ => Real.log x ^ A) =o[atTop] (fun x => x^(8*sigma)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (A : ℝ) (by positivity : 0 < 8*sigma)
  obtain ⟨xA, hxA⟩ := eventually_atTop.mp (hs.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨C+4*Ce, by positivity, max xe xA, hxe.trans_le (le_max_left _ _), ?_⟩
  intro a hAdm hx j k
  let x := a.scale
  let l := Real.log x
  let Y := a.Q1*(2 : ℝ)^j
  let R := (2 : ℝ)^k
  have hX1 : 1 < x := hxe.trans_le ((le_max_left _ _).trans hx)
  have hX0 : 0 < x := zero_lt_one.trans hX1
  have hl : 0 < l := Real.log_pos hX1
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hlarge : l^A ≤ x^(8*sigma) := by
    have h := hxA x ((le_max_right _ _).trans hx)
    change ‖l^A‖ ≤ (1 : ℝ)*‖x^(8*sigma)‖ at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] using h
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hYR : Y*R ≤ 4*x^(1-9*sigma) := dispersionAssembly_YR_bound a j k hAdm hOcc
    have hPay : R*a.U*x^sigma ≤ 4*dispersionAssemblyBudget a j A := by
      change R*a.U*x^sigma ≤ 4*(a.V*a.U^2/(Y*l^A))
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (mul_pos hY (pow_pos hl _))).mpr
      calc
        _ = a.U * (((Y*R)*x^sigma)*l^A) := by ring
        _ ≤ a.U * (((4*x^(1-9*sigma))*x^sigma)*x^(8*sigma)) := by
          gcongr
        _ = 4*a.U * ((x^(1-9*sigma)*x^sigma)*x^(8*sigma)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0,
            show 1-9*sigma+sigma+8*sigma = 1 by ring, Real.rpow_one]
          dsimp only [x, MediumAtom.scale]
          ring
    have hCross' :
        ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
          dispersionAssemblyMain a j k - (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
          C*dispersionAssemblyBudget a j A + Ce*(R*a.U*x^sigma) := by
      simpa only [dispersionAssemblyMain, dispersionAssemblyBudget, R, x, mul_div_assoc, mul_assoc]
        using hCross a hAdm ((le_max_left _ _).trans hx) j k
    refine hCross'.trans ?_
    calc
      _ ≤ C*dispersionAssemblyBudget a j A + Ce*(4*dispersionAssemblyBudget a j A) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hPay hCe.le)
      _ = _ := by ring
  · have hzero (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := not_not.mp (fun h => hOcc ⟨d,hd,r,hr,h⟩)
    rw [dispersionAssembly_S2_zero a j k hzero, norm_zero]
    dsimp only [dispersionAssemblyBudget]
    positivity

private theorem dispersionAssembly_real_error_le (s₁ s₃ : ℝ) (s₂ M P F₁ F₂ : ℂ) :
    |(s₁-2*s₂.re+s₃)-(P.re-2*F₁.re+F₂.re)| ≤
      ‖(s₁ : ℂ)-M‖ + 2*‖s₂-M-F₁‖ + ‖(s₃ : ℂ)-(M+P+F₂)‖ := by
  let e₁ := (s₁ : ℂ)-M
  let e₂ := s₂-M-F₁
  let e₃ := (s₃ : ℂ)-(M+P+F₂)
  have hr : (s₁-2*s₂.re+s₃)-(P.re-2*F₁.re+F₂.re) = (e₁-2*e₂+e₃).re := by
    simp [e₁, e₂, e₃, Complex.mul_re]
    ring
  rw [hr]
  calc
    _ ≤ ‖e₁-2*e₂+e₃‖ := Complex.abs_re_le_norm _
    _ ≤ ‖e₁-2*e₂‖+‖e₃‖ := norm_add_le _ _
    _ ≤ (‖e₁‖+‖(2:ℂ)*e₂‖)+‖e₃‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = _ := by simp [e₁, e₂, e₃]

private theorem dispersionAssembly_real_mul_re (x : ℝ) (c : ℂ) :
    ((x : ℂ)*c).re = x*c.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem dispersionAssembly_combine (a : MediumAtom) (j k A : ℕ)
    (C₁ C₂ C₃ : ℝ) (E₂ : ℂ)
    (h₁ : ‖(actualDyadicDispersionS1 a j k GevreyCutoff.cutoff : ℂ) -
      dispersionAssemblyMain a j k‖ ≤ C₁ * dispersionAssemblyBudget a j A)
    (h₂ : ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
      dispersionAssemblyMain a j k - (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
        C₂ * dispersionAssemblyBudget a j A)
    (h₃ : ‖(actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
      (dispersionAssemblyMain a j k + actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff +
        (a.V : ℂ) * E₂)‖ ≤ C₃ * dispersionAssemblyBudget a j A) :
    |actualDyadicDeletedVariance a j k GevreyCutoff.cutoff -
        ((actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff).re -
          2*a.V*(actualDyadicRetainedCrossE1 a j k).re + a.V*E₂.re)| ≤
      (C₁+2*C₂+C₃)*dispersionAssemblyBudget a j A := by
  let s₁ := actualDyadicDispersionS1 a j k GevreyCutoff.cutoff
  let s₂ := actualDyadicDispersionS2 a j k GevreyCutoff.cutoff
  let s₃ := actualDyadicDispersionS3 a j k GevreyCutoff.cutoff
  let M := dispersionAssemblyMain a j k
  let P := actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff
  let F₁ := (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k
  let F₂ := (a.V : ℂ) * E₂
  rw [actualDyadicDeletedVariance_eq_dispersion]
  calc
    _ ≤ ‖(s₁ : ℂ)-M‖ + 2*‖s₂-M-F₁‖ + ‖(s₃ : ℂ)-(M+P+F₂)‖ := by
      have hh := dispersionAssembly_real_error_le s₁ s₃ s₂ M P F₁ F₂
      simpa only [s₁, s₂, s₃, F₁, F₂, dispersionAssembly_real_mul_re, mul_assoc] using hh
    _ ≤ C₁*dispersionAssemblyBudget a j A + 2*(C₂*dispersionAssemblyBudget a j A) +
          C₃*dispersionAssemblyBudget a j A :=
      add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) h₃
    _ = _ := by ring

/-- The original real Gevrey variance equals its principal variance and
the two signed normalized modes up to arbitrary logarithmic accuracy.
No auxiliary distribution input is used in this assembly. -/
theorem exists_actualDyadicDeletedVariance_fixedCutoff_log_saving
    (B A : ℕ) (sigma kappa c0 : ℝ) (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k : ℕ,
        let T := a.U/(Real.log a.scale)^sep
        |actualDyadicDeletedVariance a j k GevreyCutoff.cutoff -
          ((actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff).re -
            2*a.V*(actualDyadicRetainedCrossE1 a j k).re + a.V*(actualSquareE2 a j k T).re)| ≤
          C*a.V*a.U^2/(a.Q1*(2 : ℝ)^j*(Real.log a.scale)^A) := by
  obtain ⟨C₁, hC₁, x₁, hx₁, hS₁⟩ := dispersionAssembly_S1_log_budget B A sigma kappa c0 hsigma.le
  obtain ⟨C₂, hC₂, x₂, hx₂, hS₂⟩ := dispersionAssembly_S2_log_budget B A sigma kappa c0 hsigma hc0
  obtain ⟨C₃, hC₃, sep, x₃, hx₃, hS₃⟩ :=
    exists_actualDyadicSquare_fixedCutoff_log_saving B A sigma kappa c0 hsigma hc0
  let C := C₁+2*C₂+C₃
  refine ⟨C, by dsimp only [C]; positivity, sep, max x₁ (max x₂ x₃),
    hx₁.trans_le (le_max_left _ _), ?_⟩
  intro a hAdm hx j k
  let T := a.U/(Real.log a.scale)^sep
  have h₁ := hS₁ a hAdm ((le_max_left _ _).trans hx) j k
  have h₂ := hS₂ a hAdm ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) j k
  have h₃ := hS₃ a hAdm ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) j k
  dsimp only at h₃
  rw [mul_add] at h₃
  change ‖(actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
      (dispersionAssemblyMain a j k + actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff +
        (a.V : ℂ) * actualSquareE2 a j k T)‖ ≤ _ at h₃
  have h₃' := h₃.trans_eq (show _ = C₃*dispersionAssemblyBudget a j A by
    unfold dispersionAssemblyBudget
    ring)
  have h := dispersionAssembly_combine a j k A C₁ C₂ C₃ (actualSquareE2 a j k T) h₁ h₂ h₃'
  simpa only [T, C, dispersionAssemblyBudget, mul_div_assoc, mul_assoc] using h

/-- The locked Cauchy estimate for the original signed block, retaining
the exact entrance correction and both normalized Fourier terms. -/
theorem exists_actualDyadicSignedBlock_fixedCutoff_cauchy_E1E2
    (B A : ℕ) (sigma kappa c0 : ℝ) (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k : ℕ,
        let T := a.U/(Real.log a.scale)^sep
        ‖actualDyadicSignedBlock a j k - actualDyadicExactProductCorrection a j k‖^2 ≤
          (4*a.V*(a.Q1*(2 : ℝ)^j)*(1+Real.log (2*a.V))^(2^(2*B)-1)) *
          ((actualPrimitiveDyadicPrincipalVariance a j k GevreyCutoff.cutoff).re -
            2*a.V*(actualDyadicRetainedCrossE1 a j k).re + a.V*(actualSquareE2 a j k T).re +
            C*a.V*a.U^2/(a.Q1*(2 : ℝ)^j*(Real.log a.scale)^A)) := by
  obtain ⟨C, hC, sep, x0, hx0, hV⟩ :=
    exists_actualDyadicDeletedVariance_fixedCutoff_log_saving B A sigma kappa c0 hsigma hc0
  refine ⟨C, hC, sep, x0, hx0, ?_⟩
  intro a hAdm hx j k
  have hnonneg (t : ℝ) : 0 ≤ GevreyCutoff.cutoff t := (GevreyCutoff.cutoff_mem_Icc t).1
  have hone (t : ℝ) (hlo : 1 ≤ t) (hhi : t ≤ 2) : GevreyCutoff.cutoff t = 1 :=
    GevreyCutoff.cutoff_eq_one ⟨hlo, hhi⟩
  have hCauchy := actualDyadicSignedBlock_cauchy_dispersion a hAdm j k
    GevreyCutoff.cutoff hnonneg hone
  rw [← actualDyadicDeletedVariance_eq_dispersion] at hCauchy
  have hV' := hV a hAdm hx j k
  dsimp only at hV'
  have hupper := (sub_le_iff_le_add).mp (abs_le.mp hV').2
  have hVa : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hlog : 0 ≤ Real.log (2*a.V) := Real.log_nonneg (by linarith)
  exact hCauchy.trans (mul_le_mul_of_nonneg_left
    (hupper.trans_eq (add_comm _ _)) (by positivity))

end

end ImbalancedChen.Part3.M001
