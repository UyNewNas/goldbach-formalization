import ImbalancedChen.Part3ActualSignedHorocycleMode
import ImbalancedChen.Part3ActualSignedFourierKernel
import ImbalancedChen.Part3ActualPhysicalKNonzeroAnchor
import Mathlib.Analysis.Normed.Module.Connected

/-! The physical nonzero Fourier modes continue the original geometric
series, with a single meromorphic germ for all critical parameters. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open Complex Set Filter Topology MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open ActualParabolicNonzeroRows20261123 ActualCriticalCuspEvaluation20261110
open NativeCuspComplexPowerFourier20261027 ComplexOrderKBridgeSourceOnly
open ActualPhysicalKNonzeroAnchor20261026b ActualPhysicalKJets20261026b

def gammaScale (s : ℂ) : ℂ := (Real.pi : ℂ)^s / Complex.Gamma s

private theorem gammaScale_ne {s : ℂ} (hs : 0 < s.re) : gammaScale s ≠ 0 :=
  div_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.Gamma_ne_zero_of_re_pos hs)

private theorem signedPower_ne {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (abs_pos.mpr
    (show (n : ℝ) ≠ 0 by exact_mod_cast hn)).ne'))

private theorem kernel_factor (n : ℤ) (y : ℝ) (s : ℂ) :
    nonzeroKExpression y n s =
      (2 * physicalK (s-1/2) (2*Real.pi*|(n : ℝ)|) y) *
        (gammaScale s * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)) := by
  unfold nonzeroKExpression physicalK gammaScale
  ring

/-- Holomorphy of the arithmetic series on its entire initial half-plane.
At a prescribed parameter the physical K asymptotic provides a nonzero
observation height and a neighborhood on which ordinary division is valid. -/
theorem geometric_initial_analytic (N : ℕ) [NeZero N] (g h : SL(2,ℤ))
    (n : ℤ) (hn : n ≠ 0) :
    AnalyticOnNhd ℂ (fun s => geometricCoefficient N g h s n) {s : ℂ | 1 < s.re} := by
  have hop : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ hop
  intro s hs
  change 1 < s.re at hs
  have hp : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have ha : 0 < 2*Real.pi*|(n : ℝ)| := by positivity
  obtain ⟨y,hy,hK⟩ := physicalK_nonzero_anchor (s-1/2) ha 0
  have hy0 : 0 < y := zero_lt_one.trans ((le_max_left _ _).trans_lt hy)
  have hden : nonzeroKExpression y n s ≠ 0 := by
    rw [kernel_factor]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hK)
      (mul_ne_zero (gammaScale_ne (by linarith)) (signedPower_ne hn _))
  have h1 : s ≠ 1 := by intro h; simp [h] at hs
  have hD := ((testedMode_regularity N g h n y hy0).2 s (by linarith) h1).div
    (kernel_entire hn hy0 s) hden
  apply (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hop.mem_nhds hs, ((kernel_entire hn hy0 s).continuousAt.eventually_ne hden)]
    with v hv hKv
  change geometricCoefficient N g h v n = testedMode N g h n y hy0 v / nonzeroKExpression y n v
  rw [testedMode_initial N g h n hn y hy0 v hv,
    mul_div_cancel_right₀ _ hKv]

private theorem critical_re (t : ℝ) : (criticalPoint t).re = 1/2 := by
  norm_num [criticalPoint,Complex.mul_re]

private theorem exists_anchor (n : ℤ) (hn : n ≠ 0) (t : ℝ) :
    ∃ y : ℝ, 0 < y ∧ nonzeroKExpression y n (criticalPoint t) ≠ 0 ∧
      nonzeroKExpression y n 2 ≠ 0 := by
  let a := 2 * Real.pi * |(n : ℝ)|
  have hp : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨q,hq,hK,hK₂⟩ :=
    ((eventually_gt_atTop a).and ((complexOrderK_eventually_ne_zero (criticalPoint t-1/2)).and
      (complexOrderK_eventually_ne_zero ((2 : ℂ)-1/2)))).exists
  let y := q/a
  have hy0 : 0 < y := div_pos (ha.trans hq) ha
  have hscale : a*y = q := by dsimp [y]; field_simp
  have unscale (ν : ℂ) (hν : complexOrderK ν q ≠ 0) : physicalK ν a y ≠ 0 := by
    rw [physicalK,hscale]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy0).ne') hν
  have hK' := unscale _ hK
  have hK₂' := unscale _ hK₂
  refine ⟨y,hy0,?_,?_⟩
  · rw [kernel_factor]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hK')
      (mul_ne_zero (gammaScale_ne (by rw [critical_re]; norm_num)) (signedPower_ne hn _))
  · rw [kernel_factor]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hK₂')
      (mul_ne_zero (gammaScale_ne (by norm_num)) (signedPower_ne hn _))

private def anchor (n : ℤ) (hn : n ≠ 0) (t : ℝ) := Classical.choose (exists_anchor n hn t)
private theorem anchor_spec (n : ℤ) (hn : n ≠ 0) (t : ℝ) :
    0 < anchor n hn t ∧ nonzeroKExpression (anchor n hn t) n (criticalPoint t) ≠ 0 ∧
      nonzeroKExpression (anchor n hn t) n 2 ≠ 0 :=
  Classical.choose_spec (exists_anchor n hn t)

/-- A representative of the geometric continuation at the requested critical
point. Its numerator is the physical Fourier integral on the same native cusp. -/
def continuedAt (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ) (hn : n ≠ 0)
    (t : ℝ) (s : ℂ) :=
  testedMode N g h n (anchor n hn t) (anchor_spec n hn t).1 s /
    nonzeroKExpression (anchor n hn t) n s

theorem continuedAt_initial_germ (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ)
    (hn : n ≠ 0) (t : ℝ) :
    (continuedAt N g h n hn t) =ᶠ[𝓝 (2 : ℂ)] (fun s => geometricCoefficient N g h s n) := by
  obtain ⟨hy,_,h₂⟩ := anchor_spec n hn t
  have hu : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hu, ((kernel_entire hn hy (2 : ℂ)).continuousAt.eventually_ne h₂)] with s hs hK
  rw [continuedAt, testedMode_initial N g h n hn _ hy s hs,
    mul_div_cancel_right₀ _ hK]

theorem continuedAt_regular (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ) (hn : n ≠ 0)
    (t : ℝ) :
    MeromorphicOn (continuedAt N g h n hn t) ({0,1} : Set ℂ)ᶜ ∧
      DifferentiableAt ℂ (continuedAt N g h n hn t) (criticalPoint t) := by
  obtain ⟨hy,hK,_⟩ := anchor_spec n hn t
  obtain ⟨hm,hd⟩ := testedMode_regularity N g h n _ hy
  have HK := kernel_entire hn hy
  have hmK : MeromorphicOn (nonzeroKExpression (anchor n hn t) n) ({0,1} : Set ℂ)ᶜ :=
    fun s _ => ((analyticOnNhd_univ_iff_differentiable.mpr HK) s (mem_univ s)).meromorphicAt
  have hs1 : criticalPoint t ≠ 1 := by
    intro H
    have e := congrArg Complex.re H
    rw [critical_re] at e
    norm_num at e
  exact ⟨hm.fun_div hmK, (hd _ (critical_re t).ge hs1).div (HK _) hK⟩

/-- All critical points use the same meromorphic germ. A Bessel zero of a
height selected for another point only changes a removable representative. -/
theorem continuedAt_same_germ (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ)
    (hn : n ≠ 0) (t u : ℝ) (s : ℂ) (hs : s ∈ ({0,1} : Set ℂ)ᶜ) :
    continuedAt N g h n hn t =ᶠ[𝓝[≠] s] continuedAt N g h n hn u := by
  let U := ({0,1} : Set ℂ)ᶜ
  let F := fun v => continuedAt N g h n hn t v - continuedAt N g h n hn u v
  have hF : MeromorphicOn F U := (continuedAt_regular N g h n hn t).1.fun_sub
    (continuedAt_regular N g h n hn u).1
  have hU : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ)
      ((Set.finite_singleton (1 : ℂ)).insert 0).countable).isPreconnected
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have near := (continuedAt_initial_germ N g h n hn t).trans
    (continuedAt_initial_germ N g h n hn u).symm
  have H₂ : meromorphicOrderAt F (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with v hv
    exact sub_eq_zero.mpr hv
  have H : meromorphicOrderAt F s = ⊤ := by
    by_contra hnontop
    exact (hF.meromorphicOrderAt_ne_top_of_isPreconnected hU hs h₂ hnontop) H₂
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp H] with v hv
  exact sub_eq_zero.mp hv

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
