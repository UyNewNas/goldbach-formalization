import ImbalancedChen.Part3ActualLogHeightTests
import ImbalancedChen.Part3ActualHorocycleSynthesisBound
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Bounded centered synthesis on the dense logarithmic chart and its
actual zero-mode horocycle adjoint. -/
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane Topology Distributions ContDiff
open ActualHorocycleSynthesisBound20261112 AngularFourierUnitary20261026b
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b AllNormalizedCuspAnnihilator20261026b

private def rawSynthesis (N : ℕ) [NeZero N] (g : SL(2,ℤ)) : LogTest →ₗ[ℂ] QuotientL2 N where
  toFun f := frameZeroSeedL2 N (NeZero.pos N) g (fromLog f).toHeightSeed
  map_add' f h := by
    apply ext_inner_right ℂ
    intro v
    rw [inner_add_left,(tested_logMean N g v (f+h)).2,(tested_logMean N g v f).2,(tested_logMean N g v h).2,
      ← integral_add (tested_logMean N g v f).1 (tested_logMean N g v h).1]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      change star (f u + h u) * _ = _
      rw [star_add, add_mul]
  map_smul' c f := by
    apply ext_inner_right ℂ
    intro v
    rw [inner_smul_left,(tested_logMean N g v (c • f)).2,(tested_logMean N g v f).2,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      change star (c * f u) * _ = star c * (star (f u) * _)
      rw [star_mul', mul_assoc]

private def centeredTests (N : ℕ) [NeZero N] (g : SL(2,ℤ)) : LogTest →ₗ[ℂ] QuotientL2 N :=
  (removeConstant N).toLinearMap.comp (rawSynthesis N g)

private theorem test_bound (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (f : LogTest) :
    ‖centeredTests N g f‖ ≤ Real.sqrt 2*‖testEmbedding f‖ := by
  change ‖centeredSeed N g (fromLog f)‖ ≤ Real.sqrt 2 * ‖testEmbedding f‖
  rw [← logVector_fromLog]
  exact centered_bound N g (fromLog f)

/-- Actual bounded centered synthesis from all logarithmic incoming data. -/
def synthesis (N : ℕ) [NeZero N] (g : SL(2,ℤ)) : RealL2 →L[ℂ] QuotientL2 N :=
  (centeredTests N g).extendOfNorm testEmbedding

theorem synthesis_test (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (f : LogTest) :
    synthesis N g (testEmbedding f) = centeredSeed N g (fromLog f) :=
  LinearMap.extendOfNorm_eq test_dense ⟨_,test_bound N g⟩ f

theorem synthesis_norm_le (N : ℕ) [NeZero N] (g : SL(2,ℤ)) :
    ‖synthesis N g‖ ≤ Real.sqrt 2 :=
  LinearMap.opNorm_extendOfNorm_le test_dense (Real.sqrt_nonneg _) (test_bound N g)

set_option maxHeartbeats 800000 in
private theorem mean_local (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) :
    LocallyIntegrable (logMean N g V) := by
  intro u
  let β : ContDiffBump u := ⟨1,2,by norm_num,by norm_num⟩
  have hcs : HasCompactSupport (fun v : ℝ => (β v : ℂ)) :=
    β.hasCompactSupport.comp_left (show (↑(0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero)
  let f : LogTest := ⟨fun v => (β v : ℂ),Complex.ofRealCLM.contDiff.comp β.contDiff,hcs,subset_univ _⟩
  refine ⟨Metric.ball u 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩
  apply (tested_logMean N g V f).1.integrableOn.congr_fun _ measurableSet_ball
  intro v hv
  change star (β v : ℂ)*_ = _
  have hv' : v ∈ Metric.closedBall u β.rIn := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le
  rw [β.one_of_mem_closedBall hv']
  simp

set_option maxHeartbeats 800000 in
theorem log_adjoint_ae (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) :
    (synthesis N g).adjoint V =ᵐ[volume] logMean N g (removeConstant N V) := by
  let v := (synthesis N g).adjoint V
  have H (f : LogTest) : (∫ u,star (f u)*v u) = ∫ u,star (f u)*logMean N g (removeConstant N V) u := by
    calc
      _ = inner ℂ (testEmbedding f) v := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [test_ae f] with u hu
        simp only [RCLike.inner_apply', ← Complex.star_def, hu]
      _ = inner ℂ (synthesis N g (testEmbedding f)) V := (synthesis N g).adjoint_inner_right _ _
      _ = _ := by
        rw [synthesis_test,centeredSeed]
        let P := frameZeroSeedL2 N (NeZero.pos N) g (fromLog f).toHeightSeed
        let C := ℂ ∙ constantL2 N
        change inner ℂ (P-C.starProjection P) V = _
        rw [inner_sub_left,C.inner_starProjection_left_eq_right,← inner_sub_right]
        exact (tested_logMean N g (removeConstant N V) f).2
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp v).locallyIntegrable (by norm_num))
    (mean_local N g (removeConstant N V))
  intro φ hd hc
  have hcs : HasCompactSupport (fun x : ℝ => (φ x : ℂ)) :=
    hc.comp_left (show (↑(0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero)
  let f : LogTest := ⟨fun x => (φ x : ℂ),Complex.ofRealCLM.contDiff.comp hd,hcs,subset_univ _⟩
  have hExpanded : (∫ u : ℝ, star (φ u : ℂ) * v u) =
      ∫ u : ℝ, star (φ u : ℂ) * logMean N g (removeConstant N V) u := H f
  simpa only [Complex.star_def,Complex.conj_ofReal,Complex.real_smul] using hExpanded

theorem logMean_memLp (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) :
    MemLp (logMean N g (removeConstant N V)) 2 volume :=
  (memLp_congr_ae (log_adjoint_ae N g V)).mp (Lp.memLp ((synthesis N g).adjoint V))

end
end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
