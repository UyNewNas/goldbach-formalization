import ImbalancedChen.Part3ActualCutPlaneKOrderRotation
import ImbalancedChen.Part3ActualICoreZeroOrderDerivative

/-! Slit analyticity of the original K expression in the argument, including
the existing removable order-zero value. -/

namespace ImbalancedChen.Part3

noncomputable section
open Set Filter
open scoped Topology
open GeneralComplexISeriesSourceOnly GeneralIOrderHolomorphySourceOnly
open ActualComplexArgumentISlit20261026b ActualICoreZeroOrderDerivative20261026b

namespace ActualCutPlaneKIModel20261026b

theorem cutPlaneKNonintegral_analyticOnNhd {nu : ℂ}
    (hL : -1 < nu.re) (hU : nu.re < 1) :
    AnalyticOnNhd ℂ (cutPlaneKNonintegral nu) Complex.slitPlane := by
  have hminus : -1 < (-nu).re := by rw [Complex.neg_re]; linarith
  exact analyticOnNhd_const.mul
    ((complexArgumentI_analyticOnNhd hminus).sub (complexArgumentI_analyticOnNhd hL))

end ActualCutPlaneKIModel20261026b

namespace ActualCutPlaneKZeroModel20261026b

theorem complexArgumentI_order_zero_hasDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun nu : ℂ => complexArgumentI nu z)
      (Complex.log (z / 2) * complexArgumentI 0 z + coreOrderDerivativeZero ((z / 2) ^ (2 : ℕ))) 0 := by
  have hbase : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have hp : HasDerivAt (fun nu : ℂ => (z / 2) ^ nu) (Complex.log (z / 2)) 0 := by
    simpa only [id_eq, Complex.cpow_zero, one_mul, mul_one] using
      (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl hbase)
  have hc : HasDerivAt (fun nu : ℂ => generalICore nu ((z / 2) ^ (2 : ℕ)))
      (coreOrderDerivativeZero ((z / 2) ^ (2 : ℕ))) 0 :=
    (analyticAt_generalICore_order 0 ((z / 2) ^ (2 : ℕ)) (by norm_num)).differentiableAt.hasDerivAt
  have hvalue : Complex.log (z / 2) * generalICore 0 ((z / 2) ^ (2 : ℕ)) +
        (z / 2) ^ (0 : ℂ) * coreOrderDerivativeZero ((z / 2) ^ (2 : ℕ)) =
      Complex.log (z / 2) * complexArgumentI 0 z + coreOrderDerivativeZero ((z / 2) ^ (2 : ℕ)) := by
    rw [complexArgumentI, Complex.cpow_zero, one_mul, one_mul]
  rw [← hvalue]
  exact hp.mul hc

theorem cutPlaneKZero_eq_formula {z : ℂ} (hz : z ≠ 0) :
    cutPlaneKZero z = -(Complex.log (z / 2) * complexArgumentI 0 z +
      coreOrderDerivativeZero ((z / 2) ^ (2 : ℕ))) := by
  unfold cutPlaneKZero
  rw [(complexArgumentI_order_zero_hasDerivAt hz).deriv]

theorem cutPlaneKZero_analyticAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ cutPlaneKZero z := by
  have hh : AnalyticAt ℂ (fun w : ℂ => w / 2) z := analyticAt_id.div_const
  have hlog : AnalyticAt ℂ (fun w : ℂ => Complex.log (w / 2)) z :=
    hh.clog (halfArgument_mem_slit hz)
  have hI := complexArgumentI_analyticAt (nu := 0) (by norm_num) hz
  have hcore := (coreOrderDerivativeZero_analyticAt ((z / 2) ^ (2 : ℕ))).comp_of_eq (hh.pow 2) rfl
  have hf := ((hlog.mul hI).add hcore).neg
  apply hf.congr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact (cutPlaneKZero_eq_formula (Complex.slitPlane_ne_zero hw)).symm

theorem cutPlaneKZero_analyticOnNhd : AnalyticOnNhd ℂ cutPlaneKZero Complex.slitPlane :=
  fun _ hz => cutPlaneKZero_analyticAt hz

end ActualCutPlaneKZeroModel20261026b

namespace ActualCutPlaneKOrderZeroRemovable20261026b

open ActualCutPlaneKIModel20261026b ActualCutPlaneKZeroModel20261026b

theorem cutPlaneKWithZero_analyticOnNhd {nu : ℂ} (hL : -1 < nu.re) (hU : nu.re < 1) :
    AnalyticOnNhd ℂ (cutPlaneKWithZero nu) Complex.slitPlane := by
  by_cases hnu : nu = 0
  · subst nu
    rw [show cutPlaneKWithZero 0 = cutPlaneKZero from funext cutPlaneKWithZero_zero]
    exact cutPlaneKZero_analyticOnNhd
  · rw [show cutPlaneKWithZero nu = cutPlaneKNonintegral nu from
      funext (cutPlaneKWithZero_of_ne_zero hnu)]
    exact cutPlaneKNonintegral_analyticOnNhd hL hU

end ActualCutPlaneKOrderZeroRemovable20261026b

end
end ImbalancedChen.Part3
