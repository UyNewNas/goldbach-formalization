import ImbalancedChen.Part3NormalizedCuspCylinderL2

/-! The actual native quotient Fourier coefficient lies in the physical
high-height L² space with density y⁻², for every signed mode. -/

namespace ImbalancedChen.Part3.NormalizedCuspFourierHeightL220261026b

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped MatrixGroups UpperHalfPlane
open Gamma0QuotientCellPushforward20261025a
open CuspCylinderMeasure20261024z
open ActualHighStripNativeCylinderMeasure20261026b
open NormalizedCuspCylinderL220261026b
open NormalizedCuspCompactFourierFubini20261026b

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem actual_frameFourier_memLp_high_height (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) (f : Lp ℂ 2 (carrierPushforward N)) (m : ℤ) :
    MemLp (fun y : PositiveHeight => frameFourier N hN g f m (y : ℝ)) 2
      (heightMeasure.restrict {y : PositiveHeight | Y ≤ (y : ℝ)}) := by
  let U := normalizedCuspCylinder N hN g hY f
  let ν := heightMeasure.restrict {y : PositiveHeight | Y ≤ (y : ℝ)}
  let C : PositiveHeight → ℂ := fun y =>
    _root_.fourierCoeff (fun x : UnitAddCircle => U (x, y)) m
  have hsquare : Integrable (fun p : CuspCylinder => ‖U p‖ ^ 2)
      (AddCircle.haarAddCircle.prod ν) := by
    have htail : closedCylinderTail Y =
        (univ : Set UnitAddCircle) ×ˢ {y : PositiveHeight | Y ≤ (y : ℝ)} := by
      ext p
      simp [closedCylinderTail]
    have hprod : cylinderMeasure.restrict (closedCylinderTail Y) =
        AddCircle.haarAddCircle.prod ν := by
      rw [cylinderMeasure, htail, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [← hprod]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hC : Measurable C := by
    have hweighted : StronglyMeasurable (fun p : CuspCylinder =>
        _root_.fourier (-m) p.1 * U p) :=
      ((_root_.fourier (-m)).continuous.comp continuous_fst).stronglyMeasurable.mul
        (Lp.stronglyMeasurable U)
    exact hweighted.integral_prod_left'.measurable
  have henergy : ∀ᵐ y ∂ν, ‖C y‖ ^ 2 ≤
      ∫ x : UnitAddCircle, ‖U (x, y)‖ ^ 2 ∂AddCircle.haarAddCircle := by
    filter_upwards [normalizedCuspCylinder_all_coefficients N hN g hY f] with y hy
    let fy : UnitAddCircle → ℂ := fun x => U (x, y)
    have hcoeff : _root_.fourierCoeff (hy.1.toLp fy) m = C y :=
      congrFun (_root_.fourierCoeff_congr_ae hy.1.coeFn_toLp) m
    have hi : (∫ x : UnitAddCircle, ‖(hy.1.toLp fy) x‖ ^ 2
        ∂AddCircle.haarAddCircle) =
        ∫ x : UnitAddCircle, ‖U (x, y)‖ ^ 2 ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [hy.1.coeFn_toLp] with x hx
      rw [hx]
    have hparse := _root_.hasSum_sq_fourierCoeff (hy.1.toLp fy)
    have hb := hparse.summable.le_tsum m (fun n _ => sq_nonneg
      (‖_root_.fourierCoeff (hy.1.toLp fy) n‖))
    rwa [hparse.tsum_eq, hcoeff, hi] at hb
  have hCm : MemLp C 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
    apply hsquare.integral_prod_right.mono'
      ((hC.norm.pow_const 2).aestronglyMeasurable)
    filter_upwards [henergy] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖C y‖)] using hy
  refine MemLp.ae_eq ?_ hCm
  filter_upwards [normalizedCuspCylinder_all_coefficients N hN g hY f] with y hy
  exact hy.2 m

end
end ImbalancedChen.Part3.NormalizedCuspFourierHeightL220261026b
