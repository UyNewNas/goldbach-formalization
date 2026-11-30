import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Manuscript-specific rational log primitive for positive affine residual
weights in the U3/U4 H248→H430 cell integration. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section

private def affinePrimitive (α β : ℝ) (t : ℝ) : ℝ :=
  (4 / α) * (Real.log t - Real.log (α + β * t))

theorem affine_weight_interval_integral
    {α β l u : ℝ} (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u)
    (hRl : 0 < α + β * l) (hRu : 0 < α + β * u) :
    (∫ t in l..u, 4 / ((α + β * t) * t)) =
      (4 / α) * ((Real.log u - Real.log (α + β * u)) -
        (Real.log l - Real.log (α + β * l))) := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc l u) :
      0 < t ∧ 0 < α + β * t := by
    have ht' : t ∈ Set.Icc l u := by simpa [Set.uIcc_of_le hlu] using ht
    have htp : 0 < t := hl.trans_le ht'.1
    refine ⟨htp, ?_⟩
    by_cases hb : 0 ≤ β
    · have hnonneg := mul_nonneg hb (sub_nonneg.mpr ht'.1)
      nlinarith only [hRl, hnonneg]
    · have hnonneg := mul_nonneg (show 0 ≤ -β by linarith) (sub_nonneg.mpr ht'.2)
      nlinarith only [hRu, hnonneg]
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc l u) :
      HasDerivAt (affinePrimitive α β) (4 / ((α + β * t) * t)) t := by
    obtain ⟨htp, hrt⟩ := hpos t ht
    have hlin : HasDerivAt (fun x : ℝ => α + β * x) β t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul β).const_add α)
    have hbase : HasDerivAt (affinePrimitive α β)
        ((4 / α) * (t⁻¹ - β / (α + β * t))) t := by
      exact ((Real.hasDerivAt_log htp.ne').sub (hlin.log hrt.ne')).const_mul (4 / α)
    have heq : (4 / α) * (t⁻¹ - β / (α + β * t)) =
        4 / ((α + β * t) * t) := by
      have hrtRev : t * β + α ≠ 0 := by
        nlinarith only [hrt]
      field_simp [hα.ne', htp.ne', hrt.ne', hrtRev]
      have hc : (t * β + α) * (t * β + α)⁻¹ = (1 : ℝ) :=
        mul_inv_cancel₀ hrtRev
      have hid : (1 : ℝ) - t * β * (t * β + α)⁻¹ =
          α * (t * β + α)⁻¹ := by
        calc
          1 - t * β * (t * β + α)⁻¹ =
              (t * β + α) * (t * β + α)⁻¹ -
                t * β * (t * β + α)⁻¹ := by rw [hc]
          _ = α * (t * β + α)⁻¹ := by ring
      simpa only [div_eq_mul_inv, add_comm] using hid
    rw [← heq]
    exact hbase
  have hlin : Continuous (fun t : ℝ => α + β * t) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => 4 / ((α + β * t) * t)) (Set.uIcc l u) := by
    apply ContinuousOn.div continuousOn_const (hlin.continuousOn.mul continuous_id.continuousOn)
    intro t ht
    obtain ⟨htp, hrt⟩ := hpos t ht
    exact mul_ne_zero hrt.ne' htp.ne'
  calc
    _ = affinePrimitive α β u - affinePrimitive α β l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    _ = _ := by dsimp [affinePrimitive]; ring


/-- The exact rational logarithm ratio consumed by the 219-cell external
certificate; no numerical approximation is used. -/
theorem affine_weight_interval_integral_log_ratio
    {α β l u : ℝ} (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u)
    (hRl : 0 < α + β * l) (hRu : 0 < α + β * u) :
    (∫ t in l..u, 4 / ((α + β * t) * t)) =
      (4 / α) * Real.log ((u * (α + β * l)) / (l * (α + β * u))) := by
  rw [affine_weight_interval_integral hα hl hlu hRl hRu]
  have hu : 0 < u := hl.trans_le hlu
  have hnum : u * (α + β * l) ≠ 0 := mul_ne_zero hu.ne' hRl.ne'
  have hden : l * (α + β * u) ≠ 0 := mul_ne_zero hl.ne' hRu.ne'
  rw [Real.log_div hnum hden, Real.log_mul hu.ne' hRl.ne',
    Real.log_mul hl.ne' hRu.ne']
  ring


end
end ImbalancedChen.Part5UpperTables.OriginalU34
