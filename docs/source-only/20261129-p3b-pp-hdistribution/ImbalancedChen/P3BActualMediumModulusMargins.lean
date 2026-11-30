import ImbalancedChen.Part3E1MediumMargins
import ImbalancedChen.ActualSelectedPairFactorization
import Batteries.Tactic.OpenPrivate

/-! Exact passage from the manuscript's three endpoint monomials to
all four strict restricted-medium inequalities. The endpoint losses are
charged BEFORE the atom is admitted, not to its returned discrepancy. -/
namespace ImbalancedChen.P3BActualMediumModulusMargins
noncomputable section
open Part3
open private logCoord_mul logCoord_div logCoord_pow logCoord_rpow logCoord_scale logCoord_lt_iff from ImbalancedChen.Part3E1MediumMargins

private theorem logCoord_le (d : MediumAtom) (hx : 1<d.scale)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    d.logScaleCoord a≤d.logScaleCoord b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos hx).le

/-- All four size tests, allowing a factor x^(zeta/32) in EACH
dyadic modulus endpoint. This includes any permitted small-beta
attachment in that combined endpoint allowance. The worst of the
three source margins is 2*zeta; no unproved improvement is used. -/
theorem medium_four_ranges_of_endpoint_monomials
    (d : MediumAtom) {zeta sigma alpha A B₁ B₂ B₃ : ℝ}
    (hx : 1<d.scale) (hzeta : 0<zeta) (hsigma : sigma≤zeta/2000)
    (hU : 1≤d.U) (hQ₁ : 1≤d.Q1) (hQ₂ : 1≤d.Q2) (hQ₃ : 1≤d.Q3)
    (hN : 0<(d.residue.natAbs:ℝ))
    (hNcap : (d.residue.natAbs:ℝ)≤d.scale^alpha)
    (hA : 0<A) (hB₁ : 0<B₁) (hB₂ : 0<B₂) (hB₃ : 0<B₃)
    (hAU : d.U=A*d.scale^zeta)
    (hfirst : B₁≤A)
    (hM₁ : A^2*B₂*B₃^2≤d.scale^(1-3*zeta))
    (hM₂ : d.scale^(7*alpha/32)*A*B₁*B₂^5*B₃^2≤d.scale^(2-3*zeta))
    (hM₃ : (A*B₃/B₂)^(7/16:ℝ)*A*B₁*B₂^5*B₃^2≤d.scale^(2-2*zeta))
    (hE₁ : d.Q1≤B₁*d.scale^(zeta/32))
    (hE₂ : d.Q2≤B₂*d.scale^(zeta/32))
    (hE₃ : d.Q3≤B₃*d.scale^(zeta/32)) :
    d.Q1<d.U*d.scale^(-sigma) ∧
    d.U^2*d.Q2*d.Q3^2<d.scale^(1-8*sigma) ∧
    (d.residue.natAbs:ℝ)^(7/32:ℝ)*d.U*d.Q1*d.Q2^5*d.Q3^2<
      d.scale^(2-15*sigma) ∧
    d.U^(1+2*(7/32:ℝ))*d.Q1*d.Q2^(5-2*(7/32:ℝ))*d.Q3^(2+2*(7/32:ℝ))<
      d.scale^(2-15*sigma) := by
  have hx0 : 0<d.scale := zero_lt_one.trans hx
  have hU0 := zero_lt_one.trans_le hU
  have hQ10 := zero_lt_one.trans_le hQ₁
  have hQ20 := zero_lt_one.trans_le hQ₂
  have hQ30 := zero_lt_one.trans_le hQ₃
  have hlogAU : d.logScaleCoord d.U = d.logScaleCoord A+zeta := by
    rw [hAU,logCoord_mul d hA (by positivity),logCoord_rpow d hx0,logCoord_scale d hx,mul_one]
  have hlogN := logCoord_le d hx hN hNcap
  have hlogFirst := logCoord_le d hx hB₁ hfirst
  have hlogM₁ := logCoord_le d hx (by positivity : 0<A^2*B₂*B₃^2) hM₁
  have hlogM₂ := logCoord_le d hx (by positivity : 0<d.scale^(7*alpha/32)*A*B₁*B₂^5*B₃^2) hM₂
  have hlogM₃ := logCoord_le d hx (by positivity : 0<(A*B₃/B₂)^(7/16:ℝ)*A*B₁*B₂^5*B₃^2) hM₃
  have hlogE₁ := logCoord_le d hx hQ10 hE₁
  have hlogE₂ := logCoord_le d hx hQ20 hE₂
  have hlogE₃ := logCoord_le d hx hQ30 hE₃
  simp (disch := positivity) only [logCoord_mul,logCoord_div,logCoord_pow,logCoord_rpow,logCoord_scale d hx,mul_one] at hlogN hlogM₁ hlogM₂ hlogM₃ hlogE₁ hlogE₂ hlogE₃
  norm_num at hlogN hlogM₁ hlogM₂ hlogM₃
  refine ⟨?_,?_,?_,?_⟩
  · apply (logCoord_lt_iff d hx hQ10 (by positivity)).mp
    simp (disch := positivity) only [logCoord_mul,logCoord_rpow,logCoord_scale d hx,mul_one]
    linarith only [hlogAU,hlogFirst,hlogE₁,hsigma,hzeta]
  · apply (logCoord_lt_iff d hx (by positivity) (by positivity)).mp
    simp (disch := positivity) only [logCoord_mul,logCoord_pow,logCoord_rpow,logCoord_scale d hx,mul_one]
    norm_num
    linarith only [hlogAU,hlogM₁,hlogE₂,hlogE₃,hsigma,hzeta]
  · apply (logCoord_lt_iff d hx (by positivity) (by positivity)).mp
    simp (disch := positivity) only [logCoord_mul,logCoord_pow,logCoord_rpow,logCoord_scale d hx,mul_one]
    norm_num
    linarith only [hlogAU,hlogM₂,hlogN,hlogE₁,hlogE₂,hlogE₃,hsigma,hzeta]
  · apply (logCoord_lt_iff d hx (by positivity) (by positivity)).mp
    simp (disch := positivity) only [logCoord_mul,logCoord_rpow,logCoord_scale d hx,mul_one]
    norm_num
    linarith only [hlogAU,hlogM₃,hlogE₁,hlogE₂,hlogE₃,hsigma,hzeta]

/-- The already verified selected-pair capacity proof gives the source
monomials; the new lemma supplies all four strict medium gates at the
actual dyadic endpoint lengths. No spectral estimate is asserted. -/
theorem medium_four_ranges_of_selected_pair_endpoints
    (d : MediumAtom) {zeta sigma alpha theta A B₁ B₂ B₃ : ℝ}
    (hx : 1<d.scale) (hzeta : 0<zeta) (hsigma : sigma≤zeta/2000)
    (hU : 1≤d.U) (hQ₁ : 1≤d.Q1) (hQ₂ : 1≤d.Q2) (hQ₃ : 1≤d.Q3)
    (hN : 0<(d.residue.natAbs:ℝ)) (hNcap : (d.residue.natAbs:ℝ)≤d.scale^alpha)
    (hA : 0<A) (hB₁ : 0<B₁) (hB₂ : 0<B₂) (hB₃ : 0<B₃)
    (hAU : d.U=A*d.scale^zeta)
    (hfirst : B₁≤A)
    (hcap : A*B₂*B₃≤d.scale^(theta-2*zeta))
    (hblower : d.scale^(2*theta-1)≤B₂)
    (hbupper : B₂≤d.scale^(actualSelectedSubproductUpper alpha theta))
    (hE₁ : d.Q1≤B₁*d.scale^(zeta/32))
    (hE₂ : d.Q2≤B₂*d.scale^(zeta/32))
    (hE₃ : d.Q3≤B₃*d.scale^(zeta/32)) :
    d.Q1<d.U*d.scale^(-sigma) ∧
    d.U^2*d.Q2*d.Q3^2<d.scale^(1-8*sigma) ∧
    (d.residue.natAbs:ℝ)^(7/32:ℝ)*d.U*d.Q1*d.Q2^5*d.Q3^2<
      d.scale^(2-15*sigma) ∧
    d.U^(1+2*(7/32:ℝ))*d.Q1*d.Q2^(5-2*(7/32:ℝ))*d.Q3^(2+2*(7/32:ℝ))<
      d.scale^(2-15*sigma) := by
  obtain ⟨hm₁,hm₂,hm₃⟩ := selectedPair_monomials hx hA hB₁ hB₂ hB₃ hcap hblower hbupper hfirst
  exact medium_four_ranges_of_endpoint_monomials d hx hzeta hsigma hU hQ₁ hQ₂ hQ₃
    hN hNcap hA hB₁ hB₂ hB₃ hAU hfirst
    (hm₁.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)))
    (hm₂.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)))
    (hm₃.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))) hE₁ hE₂ hE₃

end
end ImbalancedChen.P3BActualMediumModulusMargins

