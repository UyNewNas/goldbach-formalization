import ImbalancedChen.P3BM001PrimitivePrincipalVariance
import ImbalancedChen.P3BM001ActualDispersionAssembly

/-!
Use the original family-wide auxiliary Siegel–Walfisz property in the
already proved actual Gevrey Cauchy estimate. The finite retained E1
estimate pays the first signed Fourier term. The exact E2 and the
exact-product correction remain visible.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Filter
open private square_payment_log_le_power from ImbalancedChen.P3BM001ActualSquarePayments

/-- The locked actual-block Cauchy bound after paying the principal
variance with the original auxiliary-coprimality Siegel–Walfisz estimate. -/
theorem exists_fixedCutoff_cauchy_E1E2_of_uniformAuxiliarySW
    {ι : Type*} (F : ι → MediumAtom) (B C0 A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0)
    (hAdm : ∀ i, MediumAdmissible B sigma kappa c0 (F i))
    (hSW : UniformAuxiliarySW F C0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → ∀ j k : ℕ,
        let d := F i
        let T := d.U/(Real.log d.scale)^sep
        ‖actualDyadicSignedBlock d j k - actualDyadicExactProductCorrection d j k‖^2 ≤
          (4*d.V*(d.Q1*(2 : ℝ)^j)*(1+Real.log (2*d.V))^(2^(2*B)-1)) *
            (-2*d.V*(actualDyadicRetainedCrossE1 d j k).re +
              d.V*(actualSquareE2 d j k T).re +
              C*d.V*d.U^2/(d.Q1*(2 : ℝ)^j*(Real.log d.scale)^A)) := by
  obtain ⟨CP,hCP,xP,_,hP⟩ := uniformAuxiliarySW_actualPrimitiveDyadicPrincipalVariance
    F B C0 sigma kappa c0 hsigma hAdm hSW (A : ℝ)
    GevreyCutoff.cutoff (fun t => GevreyCutoff.cutoff_mem_Icc t)
  obtain ⟨CA,hCA,sep,xA,hxA,hA⟩ :=
    exists_actualDyadicSignedBlock_fixedCutoff_cauchy_E1E2 B A sigma kappa c0 hsigma hc0
  refine ⟨CA+CP, by positivity, sep, max xP xA, hxA.trans_le (le_max_right _ _), ?_⟩
  intro i hi j k
  dsimp only
  let d := F i
  let Y := d.Q1*(2 : ℝ)^j
  let T := d.U/(Real.log d.scale)^sep
  let L := 4*d.V*Y*(1+Real.log (2*d.V))^(2^(2*B)-1)
  let E := -2*d.V*(actualDyadicRetainedCrossE1 d j k).re + d.V*(actualSquareE2 d j k T).re
  let P := actualPrimitiveDyadicPrincipalVariance d j k GevreyCutoff.cutoff
  let R := d.V*d.U^2/(Y*(Real.log d.scale)^A)
  have hp := hP i ((le_max_left _ _).trans hi) j k
  have hPr : P.re ≤ CP*R := by
    have hp' := (Complex.re_le_norm P).trans hp
    rw [Real.rpow_natCast] at hp'
    exact hp'.trans_eq (by dsimp only [R,Y,d]; ring)
  have ha : ‖actualDyadicSignedBlock d j k - actualDyadicExactProductCorrection d j k‖^2 ≤
      L*(P.re + E + CA*d.V*d.U^2/(Y*(Real.log d.scale)^A)) := by
    convert hA d (hAdm i) ((le_max_right _ _).trans hi) j k using 1
    dsimp only [L,P,E,Y,T]
    ring
  have hV : 1 ≤ d.V := (hAdm i).2.1
  have hQ : 1 ≤ d.Q1 := (hAdm i).2.2.1
  have hlog : 0 ≤ Real.log (2*d.V) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ L := by dsimp only [L,Y]; positivity
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hL)
  calc
    _ ≤ CP*R + E + CA*d.V*d.U^2/(Y*(Real.log d.scale)^A) :=
      add_le_add (add_le_add hPr le_rfl) le_rfl
    _ = E + (CA+CP)*d.V*d.U^2/(Y*(Real.log d.scale)^A) := by dsimp only [R]; ring

/-- Pay the actual finite retained E1 in the family-uniform Cauchy bound.
The same auxiliary SW hypothesis pays the principal variance, leaving
only the signed actual E2 and the original exact-product correction. -/
theorem exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW
    {ι : Type*} (F : ι → MediumAtom) (B C0 A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0)
    (hAdm : ∀ i, MediumAdmissible B sigma kappa c0 (F i))
    (hSW : UniformAuxiliarySW F C0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → ∀ j k : ℕ,
        let d := F i
        let T := d.U/(Real.log d.scale)^sep
        ‖actualDyadicSignedBlock d j k - actualDyadicExactProductCorrection d j k‖^2 ≤
          (4*d.V*(d.Q1*(2 : ℝ)^j)*(1+Real.log (2*d.V))^(2^(2*B)-1)) *
            (d.V*(actualSquareE2 d j k T).re +
              C*d.V*d.U^2/(d.Q1*(2 : ℝ)^j*(Real.log d.scale)^A)) := by
  obtain ⟨CA,hCA,sep,xA,hxA,hA⟩ :=
    exists_fixedCutoff_cauchy_E1E2_of_uniformAuxiliarySW F B C0 A sigma kappa c0
      hsigma hc0 hAdm hSW
  obtain ⟨CE,hCE,xE,hE⟩ := exists_actualDyadicRetainedCrossE1_power_saving hsigma hc0
  obtain ⟨xL,hL⟩ := eventually_atTop.mp
    (square_payment_log_le_power A (half_pos hsigma))
  refine ⟨CA+2*CE, by positivity, sep, max xA (max xE xL),
    hxA.trans_le (le_max_left _ _), ?_⟩
  intro i hi j k
  dsimp only
  let d := F i
  let Y := d.Q1*(2 : ℝ)^j
  let l := Real.log d.scale
  let E₁ := actualDyadicRetainedCrossE1 d j k
  have hxA' : xA ≤ d.scale := (le_max_left _ _).trans hi
  have hxE : xE ≤ d.scale := (le_max_left _ _).trans ((le_max_right _ _).trans hi)
  have hxL : xL ≤ d.scale := (le_max_right _ _).trans ((le_max_right _ _).trans hi)
  have hx1 : 1 < d.scale := hxA.trans_le hxA'
  have hx0 : 0 < d.scale := zero_lt_one.trans hx1
  have hl : 0 < l := Real.log_pos hx1
  have hV : 1 ≤ d.V := (hAdm i).2.1
  have hQ : 1 ≤ d.Q1 := (hAdm i).2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hdecay : d.scale^(-sigma/2) ≤ 1/l^A := by
    rw [show -sigma/2 = -(sigma/2) by ring, Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hl A) (hL d.scale hxL)
  have hE₁ : ‖E₁‖ ≤ CE*d.U^2/(Y*l^A) := by
    calc
      _ ≤ CE*(d.U^2/((2 : ℝ)^j*d.Q1))*d.scale^(-sigma/2) :=
        hE B kappa d (hAdm i) hxE j k
      _ ≤ CE*(d.U^2/((2 : ℝ)^j*d.Q1))*(1/l^A) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = _ := by dsimp only [Y]; ring
  have hneg : -E₁.re ≤ ‖E₁‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hpay : -2*d.V*E₁.re ≤ (2*CE)*d.V*d.U^2/(Y*l^A) := by
    calc
      _ = (2*d.V)*(-E₁.re) := by ring
      _ ≤ (2*d.V)*(CE*d.U^2/(Y*l^A)) :=
        mul_le_mul_of_nonneg_left (hneg.trans hE₁) (by positivity)
      _ = _ := by ring
  have hlogV : 0 ≤ Real.log (2*d.V) := Real.log_nonneg (by linarith)
  refine (hA i hxA' j k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ (2*CE)*d.V*d.U^2/(Y*l^A) +
        d.V*(actualSquareE2 d j k (d.U/l^sep)).re + CA*d.V*d.U^2/(Y*l^A) :=
      add_le_add (add_le_add hpay le_rfl) le_rfl
    _ = _ := by dsimp only [Y,l,d]; ring

end
end ImbalancedChen.Part3.M001
