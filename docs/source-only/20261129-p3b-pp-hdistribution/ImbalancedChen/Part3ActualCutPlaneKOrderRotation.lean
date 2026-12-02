import ImbalancedChen.Part3ActualComplexArgumentISlit
import ImbalancedChen.Part3GeneralIOrderHolomorphy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic

/-! The original principal-slit expressions and their removable zero in the
order variable, for the positive imaginary-axis rotation. The order-zero value
is given by the original derivative of the same I function. -/

namespace ImbalancedChen.Part3

noncomputable section
open Set Filter
open scoped Topology
open ActualComplexArgumentISlit20261026b GeneralIOrderHolomorphySourceOnly

namespace ActualCutPlaneKIModel20261026b

def cutPlaneKNonintegral (nu z : ℂ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * nu)) *
    (complexArgumentI (-nu) z - complexArgumentI nu z)

theorem sin_pi_order_ne_zero_of_positive_strip {nu : ℂ}
    (hL : 0 < nu.re) (hU : nu.re < 1) :
    Complex.sin ((Real.pi : ℂ) * nu) ≠ 0 := by
  have hg : Complex.Gamma nu * Complex.Gamma (1 - nu) ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hL)
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr hU))
  have he := Complex.Gamma_mul_Gamma_one_sub nu
  intro hs
  rw [hs, div_zero] at he
  exact hg he

theorem sin_pi_order_ne_zero_of_imaginary {nu : ℂ} (him : nu.im ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * nu) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have him0 : Real.pi * nu.im = 0 := by
    simpa using congrArg Complex.im hk
  exact (mul_ne_zero Real.pi_ne_zero him) him0

end ActualCutPlaneKIModel20261026b

namespace ActualCutPlaneKZeroModel20261026b

theorem complexArgumentI_order_analyticAt (nu : ℂ) {z : ℂ}
    (hnu : -1 < nu.re) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun mu : ℂ => complexArgumentI mu z) nu := by
  have hbase : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have hp : Differentiable ℂ (fun mu : ℂ => (z / 2) ^ mu) :=
    differentiable_id.const_cpow (Or.inl hbase)
  exact (hp.analyticAt nu).mul (analyticAt_generalICore_order nu ((z / 2) ^ (2 : ℕ)) hnu)

def cutPlaneKZero (z : ℂ) : ℂ := -deriv (fun nu : ℂ => complexArgumentI nu z) 0

end ActualCutPlaneKZeroModel20261026b

namespace ActualCutPlaneKOrderZeroRemovable20261026b

open ActualCutPlaneKIModel20261026b ActualCutPlaneKZeroModel20261026b

theorem complexArgumentI_odd_order_zero_hasDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun nu : ℂ => complexArgumentI (-nu) z - complexArgumentI nu z)
      (-2 * deriv (fun nu : ℂ => complexArgumentI nu z) 0) 0 := by
  have hd := (complexArgumentI_order_analyticAt 0 (by norm_num) hz).differentiableAt.hasDerivAt
  have hm : HasDerivAt (fun nu : ℂ => complexArgumentI (-nu) z)
      (-deriv (fun nu : ℂ => complexArgumentI nu z) 0) 0 := by
    have hd' : HasDerivAt (fun mu : ℂ => complexArgumentI mu z)
        (deriv (fun mu : ℂ => complexArgumentI mu z) 0) (-0 : ℂ) := by
      simpa only [neg_zero] using hd
    rw [← mul_neg_one]
    exact hd'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have hval : -deriv (fun nu : ℂ => complexArgumentI nu z) 0 -
      deriv (fun nu : ℂ => complexArgumentI nu z) 0 =
      -2 * deriv (fun nu : ℂ => complexArgumentI nu z) 0 := by ring
  rw [← hval]
  exact hm.sub hd

theorem cutPlaneKNonintegral_tendsto_order_zero {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun nu : ℂ => cutPlaneKNonintegral nu z) (𝓝[≠] 0) (𝓝 (cutPlaneKZero z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg : Tendsto (fun nu : ℂ =>
      (complexArgumentI (-nu) z - complexArgumentI nu z) / nu)
      (𝓝[≠] 0) (𝓝 (-2 * deriv (fun nu : ℂ => complexArgumentI nu z) 0)) := by
    simpa only [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using (complexArgumentI_odd_order_zero_hasDerivAt hz).tendsto_slope_zero
  have hs : HasDerivAt (fun nu : ℂ => Complex.sin ((Real.pi : ℂ) * nu)) (Real.pi : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
  have hslope : Tendsto (fun nu : ℂ => Complex.sin ((Real.pi : ℂ) * nu) / nu)
      (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    simpa only [zero_add, mul_zero, Complex.sin_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hs.tendsto_slope_zero
  have hratio := (hg.div hslope hpi).const_mul ((Real.pi : ℂ) / 2)
  have hconstant : (Real.pi : ℂ) / 2 *
      ((-2 * deriv (fun nu : ℂ => complexArgumentI nu z) 0) / (Real.pi : ℂ)) = cutPlaneKZero z := by
    unfold cutPlaneKZero
    field_simp [hpi]
  rw [hconstant] at hratio
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with nu hnu
  have hn : nu ≠ 0 := hnu
  change (Real.pi : ℂ) / 2 *
      (((complexArgumentI (-nu) z - complexArgumentI nu z) / nu) /
        (Complex.sin ((Real.pi : ℂ) * nu) / nu)) = cutPlaneKNonintegral nu z
  unfold cutPlaneKNonintegral
  rw [div_div_div_cancel_right₀ hn]
  ring

def cutPlaneKWithZero (nu z : ℂ) : ℂ :=
  if nu = 0 then cutPlaneKZero z else cutPlaneKNonintegral nu z

theorem cutPlaneKWithZero_zero (z : ℂ) : cutPlaneKWithZero 0 z = cutPlaneKZero z := by
  simp [cutPlaneKWithZero]

theorem cutPlaneKWithZero_of_ne_zero {nu : ℂ} (hnu : nu ≠ 0) (z : ℂ) :
    cutPlaneKWithZero nu z = cutPlaneKNonintegral nu z := by
  simp only [cutPlaneKWithZero, if_neg hnu]

theorem cutPlaneKWithZero_continuousAt_order_zero {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun nu : ℂ => cutPlaneKWithZero nu z) 0 := by
  rw [continuousAt_iff_punctured_nhds, cutPlaneKWithZero_zero]
  apply (cutPlaneKNonintegral_tendsto_order_zero hz).congr'
  filter_upwards [self_mem_nhdsWithin] with nu hnu
  exact (cutPlaneKWithZero_of_ne_zero hnu z).symm

end ActualCutPlaneKOrderZeroRemovable20261026b

end
end ImbalancedChen.Part3
