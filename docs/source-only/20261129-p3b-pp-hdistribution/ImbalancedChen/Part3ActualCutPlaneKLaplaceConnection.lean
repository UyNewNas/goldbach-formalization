import ImbalancedChen.Part3ActualComplexArgumentKHolomorphic
import ImbalancedChen.Part3ActualComplexKIConnection
import ImbalancedChen.Part3ActualComplexOrderKEntire
import ImbalancedChen.Part3ActualCutPlaneKArgumentAnalyticity
import Mathlib.Analysis.Convex.PathConnected

/-! The original principal-slit formula agrees with the actual hyperbolic
Laplace K in the right half-plane. The real-q K/I connection on the open
order strip extends to zero and purely imaginary orders by continuity in
the order, then the identity theorem applies in the argument. -/

namespace ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b

noncomputable section
open Set Filter Complex
open scoped Topology
open ActualComplexArgumentISlit20261026b ActualCutPlaneKIModel20261026b
open ActualCutPlaneKZeroModel20261026b ActualComplexArgumentKLaplace20261026b
open ActualComplexArgumentKHolomorphic20261026b ComplexOrderKBridgeSourceOnly
open ComplexOrderKEntire20261025a

private theorem cutPlaneK_openStrip_real {ν : ℂ} (hL : 0 < ν.re) (hU : ν.re < 1)
    {q : ℝ} (hq : 0 < q) : cutPlaneKWithZero ν (q : ℂ) = complexOrderK ν q := by
  have hn : ν ≠ 0 := by
    intro he
    simp [he] at hL
  rw [cutPlaneKWithZero_of_ne_zero hn, cutPlaneKNonintegral,
    complexArgumentI_real, complexArgumentI_real]
  exact (ActualComplexKIConnection.complexOrderK_eq_generalI_sub hL hU hq).symm

private theorem cutPlaneK_order_continuous_pureImaginary {ν z : ℂ}
    (hre : ν.re = 0) (him : ν.im ≠ 0) (hz : z ≠ 0) :
    ContinuousAt (fun a : ℂ => cutPlaneKWithZero a z) ν := by
  have hn : ν ≠ 0 := by
    intro he
    simp [he] at him
  have hL : -1 < ν.re := by rw [hre]; norm_num
  have hneg : -1 < (-ν).re := by rw [Complex.neg_re, hre]; norm_num
  have hI := (complexArgumentI_order_analyticAt ν hL hz).continuousAt
  have hIneg : ContinuousAt (fun a : ℂ => complexArgumentI (-a) z) ν :=
    (complexArgumentI_order_analyticAt (-ν) hneg hz).continuousAt.comp
      continuous_neg.continuousAt
  have hden : ContinuousAt (fun a : ℂ => 2 * Complex.sin ((Real.pi : ℂ) * a)) ν := by
    fun_prop
  have hs : 2 * Complex.sin ((Real.pi : ℂ) * ν) ≠ 0 :=
    mul_ne_zero (by norm_num) (sin_pi_order_ne_zero_of_imaginary him)
  change ContinuousAt (fun a : ℂ => cutPlaneKWithZero a z) ν
  have hcont : ContinuousAt (fun a : ℂ => cutPlaneKNonintegral a z) ν :=
    (continuousAt_const.div hden hs).mul (hIneg.sub hI)
  apply hcont.congr_of_eventuallyEq
  have hnear : ∀ᶠ a in 𝓝 ν, a ∈ ({0}ᶜ : Set ℂ) :=
    isOpen_compl_singleton.mem_nhds hn
  filter_upwards [hnear] with a ha
  exact cutPlaneKWithZero_of_ne_zero ha z

private theorem cutPlaneK_real {ν : ℂ}
    (horder : ν = 0 ∨ (0 < ν.re ∧ ν.re < 1) ∨ (ν.re = 0 ∧ ν.im ≠ 0))
    {q : ℝ} (hq : 0 < q) : cutPlaneKWithZero ν (q : ℂ) = complexOrderK ν q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have htransition (hre : ν.re = 0)
      (hcut : ContinuousAt (fun a : ℂ => cutPlaneKWithZero a (q : ℂ)) ν) :
      cutPlaneKWithZero ν (q : ℂ) = complexOrderK ν q := by
    let path := fun s : ℝ => ν + (s : ℂ)
    have hp : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 ν) := by
      have hc : Continuous path := by dsimp [path]; fun_prop
      have hzero : path 0 = ν := by simp [path]
      rw [← hzero]
      exact hc.continuousAt.continuousWithinAt
    have heq : (fun s : ℝ => cutPlaneKWithZero (path s) (q : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s : ℝ => complexOrderK (path s) q) := by
      have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Iio (1 : ℝ) :=
        (show ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s ∈ Iio (1 : ℝ) from
          Iio_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
      filter_upwards [hpos,hsmall] with s hs hs1
      have hpath : (path s).re = s := by simp [path,Complex.add_re,hre]
      exact cutPlaneK_openStrip_real (by rw [hpath]; exact hs) (by rw [hpath]; exact hs1) hq
    exact tendsto_nhds_unique (hcut.tendsto.comp hp)
      (((complexOrderK_hasDerivAt_all ν hq).continuousAt.tendsto.comp hp).congr' heq.symm)
  rcases horder with rfl | hpos | himag
  · exact htransition Complex.zero_re (cutPlaneKWithZero_continuousAt_order_zero hqC)
  · exact cutPlaneK_openStrip_real hpos.1 hpos.2 hq
  · exact htransition himag.1 (cutPlaneK_order_continuous_pureImaginary himag.1 himag.2 hqC)

/-- Agreement with the actual Laplace K on the original three order classes. -/
theorem cutPlaneKWithZero_eq_actual {ν z : ℂ}
    (horder : ν = 0 ∨ (0 < ν.re ∧ ν.re < 1) ∨ (ν.re = 0 ∧ ν.im ≠ 0))
    (hz : 0 < z.re) : cutPlaneKWithZero ν z = complexArgumentK ν z := by
  have hlimits : -1 < ν.re ∧ ν.re < 1 := by
    rcases horder with rfl | hopen | himag
    · norm_num
    · exact ⟨by linarith only [hopen.1], hopen.2⟩
    · rw [himag.1]; norm_num
  have hslit : rightHalfPlane ⊆ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hconvex : Convex ℝ rightHalfPlane :=
    convex_halfSpace_gt (.mk Complex.add_re Complex.smul_re) 0
  have hcut := (cutPlaneKWithZero_analyticOnNhd hlimits.1 hlimits.2).mono hslit
  have hk := complexArgumentK_analyticOnNhd ν
  let s : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
  let seq : ℕ → ℂ := fun n => (s n : ℂ)
  have hlim : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
    simpa only [seq, Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  have hpunctured : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlim, Eventually.of_forall fun n => ?_⟩
    change seq n ≠ 1
    intro heq
    have he : s n = 1 := Complex.ofReal_injective (by simpa only [seq, Complex.ofReal_one] using heq)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [s] at he
    linarith only [he, hpos]
  have hseqEq : ∃ᶠ n : ℕ in atTop, cutPlaneKWithZero ν (seq n) = complexArgumentK ν (seq n) := by
    apply Eventually.frequently
    exact Eventually.of_forall fun n => by
      change cutPlaneKWithZero ν (s n : ℂ) = complexArgumentK ν (s n : ℂ)
      rw [complexArgumentK_real]
      exact cutPlaneK_real horder (by dsimp [s]; positivity)
  exact hcut.eqOn_of_preconnected_of_frequently_eq hk hconvex.isPreconnected
    (by change 0 < (1 : ℂ).re; norm_num) (hpunctured.frequently hseqEq) hz

end
end ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b
