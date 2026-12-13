import V4MaassLogTest
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! F041.M.test: return the actual logarithmic zero-mode conclusion to
the positive physical height. The null set is transported using the
one-dimensional Jacobian on a measurable null hull, not pointwise
vanishing or global L² in logarithmic height. -/
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane Topology
open Gamma0QuotientCellPushforward20261025a
open Gamma0ActualConstantMode20261025a AllNormalizedCuspAnnihilator20261026b
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b

theorem v4_actual_frameFourier_zero_ae_of_cuspSubspace
    (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N)
    (hV : V ∈ allFrameCuspSubspace N (NeZero.pos N)) :
    ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      frameFourier N (NeZero.pos N) g V 0 y = 0 := by
  have hlog := v4_actual_logMean_ae_zero_of_cuspSubspace N g V hV
  let bad := {u : ℝ | ¬ logMean N g V u = 0}
  have hbad : (volume : Measure ℝ) bad = 0 := ae_iff.mp hlog
  let B := toMeasurable (volume : Measure ℝ) bad
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hnull : (volume : Measure ℝ) B = 0 := by
    dsimp only [B]
    rw [measure_toMeasurable]
    exact hbad
  have hmono : MonotoneOn Real.exp B := by
    intro a ha b hb hab
    exact Real.exp_le_exp.mpr hab
  have himage : (volume : Measure ℝ) (Real.exp '' B) = 0 := by
    calc
      _ = ∫⁻ u in B, ENNReal.ofReal (Real.exp u) :=
        (lintegral_deriv_eq_volume_image_of_monotoneOn hB
          (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) hmono).symm
      _ = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull]
        simp
  have hgood : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ Real.exp '' B := by
    apply ae_iff.mpr
    have hset : {a : ℝ | ¬ a ∉ Real.exp '' B} = Real.exp '' B := by
      ext a
      simp
    rw [hset]
    exact himage
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [hgood] with y hy
  intro hpos
  have hypos : 0 < y := hpos
  by_contra hne
  have hlog : logMean N g V (Real.log y) ≠ 0 := by
    intro hz
    unfold logMean at hz
    rw [Real.exp_log hypos] at hz
    have hfactor : (Real.exp (-(Real.log y / 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact hne ((mul_eq_zero.mp hz).resolve_left hfactor)
  apply hy
  refine ⟨Real.log y, subset_toMeasurable (volume : Measure ℝ) bad hlog,
    Real.exp_log hypos⟩

#print axioms v4_actual_frameFourier_zero_ae_of_cuspSubspace
end
end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
