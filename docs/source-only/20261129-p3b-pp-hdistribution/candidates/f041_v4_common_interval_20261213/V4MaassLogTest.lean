import ImbalancedChen.Part3ActualLogHeightTests
import ImbalancedChen.Part3AllNormalizedCuspAnnihilator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! V4 F041.M.test: the actual compact logarithmic zero-mode pairings
imply almost-everywhere vanishing. Local integrability is paid by the
existing integrability of the tested products, with real bumps equal
to one near each point. No global L2 assumption on logMean. -/
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane Topology Distributions ContDiff
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b AllNormalizedCuspAnnihilator20261026b
open ActualInfinityCuspAnnihilator20261026b NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b Gamma0ComplexL1PoincareUnfolding20261025a

private def realLogTest (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : LogTest := by
  have hsup : HasCompactSupport (fun u => (g u : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro u hu
    apply subset_tsupport g
    intro hz
    exact hu (by simp [hz])
  exact ⟨fun u => (g u : ℂ),
    Complex.ofRealCLM.contDiff.comp hg, hsup, subset_univ _⟩

theorem v4_actual_logMean_locallyIntegrable
    (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) :
    LocallyIntegrable (logMean N g V) volume := by
  intro x
  let b : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let f : LogTest := realLogTest b b.contDiff b.hasCompactSupport
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  have hi := (tested_logMean N g V f).1.integrableOn
    (s := Metric.ball x 1)
  refine hi.congr_fun ?_ Metric.isOpen_ball.measurableSet
  intro u hu
  have hbu : b u = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
  change star ((b u : ℝ) : ℂ) * logMean N g V u = logMean N g V u
  simp [hbu]

theorem v4_actual_logMean_ae_zero_of_cuspSubspace
    (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N)
    (hV : V ∈ allFrameCuspSubspace N (NeZero.pos N)) :
    ∀ᵐ u ∂(volume : Measure ℝ), logMean N g V u = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (v4_actual_logMean_locallyIntegrable N g V)
  intro φ hφ hc
  let f : LogTest := realLogTest φ hφ hc
  have hzero := (mem_allFrameCuspSubspace_iff N (NeZero.pos N) V).mp hV
    g (fromLog f).toHeightSeed
  calc
    (∫ u, φ u • logMean N g V u) =
        ∫ u, star (f u) * logMean N g V u := by
      apply integral_congr_ae
      filter_upwards with u
      change φ u • logMean N g V u = star ((φ u : ℝ) : ℂ) * logMean N g V u
      simp [Complex.real_smul, Complex.star_def]
    _ = 0 := (tested_logMean N g V f).2.symm.trans hzero

#print axioms v4_actual_logMean_locallyIntegrable
#print axioms v4_actual_logMean_ae_zero_of_cuspSubspace
end
end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
