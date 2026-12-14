import ImbalancedChen.P5OriginalLowerGainFullLimit

/-!
F075.raw.rev2: the explicit scalar logarithmic tail vanishes.
This consumes the already proved endpoint limit of the actual logarithmic
primitive. It closes the scalar six-tail budget, but deliberately does not
identify the ordered-domain integral with that scalar mass; that is the
remaining measure-theoretic bridge.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Filter Topology
open scoped BigOperators

/-- The rank-five scalar logarithmic tail tends to zero at the improper
small-last-coordinate endpoint. -/
theorem f075_raw_rev2_rank_five_scalar_tail_tendsto_zero
    (C h : ℝ) (hh : 0 < h) :
    Tendsto (fun epsilon : ℝ => 12 * C * f075LogTailMass 5 h epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hprimitive := f075_logTailPrimitive_tendsto_zero 4 hh
  have hscaled := tendsto_const_nhds.mul hprimitive
  refine hscaled.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with epsilon hepsilon
  have hepsilon' : epsilon ≠ 0 := ne_of_gt hepsilon
  rw [f075LogTailMass, Real.log_div hh.ne' hepsilon']
  ring

/-- The original 3+1 six-integral logarithmic tail budget also vanishes,
because its six rank-3/4/5 terms are bounded by twelve rank-five copies. -/
theorem f075_raw_rev2_six_scalar_tail_tendsto_zero
    (C h : ℝ) (hh : 0 < h) :
    Tendsto
      (fun epsilon : ℝ =>
        3 * (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon) +
          (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hfive := f075_raw_rev2_rank_five_scalar_tail_tendsto_zero C h hh
  have hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ 12 * C * f075LogTailMass 5 h epsilon := by
    filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with epsilon hepsilon
    have hmass := f075LogTailMass_nonneg 5 hepsilon (le_of_lt hh)
    exact mul_nonneg (by positivity) hmass
  have hmass_bound :
      Tendsto
        (fun epsilon : ℝ =>
          3 * (C * f075LogTailMass 3 h epsilon +
               C * f075LogTailMass 4 h epsilon +
               C * f075LogTailMass 5 h epsilon) +
            (C * f075LogTailMass 3 h epsilon +
               C * f075LogTailMass 4 h epsilon +
               C * f075LogTailMass 5 h epsilon))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero' hbound
    · filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with epsilon hepsilon
      have hL : 0 ≤ Real.log (h / epsilon) := by
        apply Real.log_nonneg
        exact (le_div_iff₀ hepsilon).2 (by linarith)
      have hpoly := f075_six_log_tail_weighted_bound
        (C := C) (epsilon := epsilon) (L := Real.log (h / epsilon))
        (by positivity) (le_of_lt hepsilon) hL
      simpa [f075LogTailMass] using hpoly
    · exact hfive
  exact hmass_bound

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_rank_five_scalar_tail_tendsto_zero
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_six_scalar_tail_tendsto_zero
