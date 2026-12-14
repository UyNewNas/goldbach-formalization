import ImbalancedChen.P5OriginalLowerGainFullLimit

/-!
F075.raw.rev2: the explicit scalar logarithmic tail vanishes.
This consumes the already proved exact improper-integral identity
`f075_orderedTailIntegral_exact` and the endpoint limit of its logarithmic
primitive. It closes the rank-3/4/5 ordered one-coordinate tail budget. The
separate comparison of this tail with the six full ideal-domain integrals
and their disjointness from restoration remains a further raw.rev2 obligation.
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

theorem f075_raw_rev2_rank_five_scalar_tail_tendsto_zero
    (C h : ℝ) (hh : 0 < h) :
    Tendsto (fun epsilon : ℝ => 12 * C * f075LogTailMass 5 h epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hprimitive := f075_logTailPrimitive_tendsto_zero 4 hh
  have hconst : Tendsto (fun _ : ℝ => 12 * C)
      (𝓝[>] (0 : ℝ)) (𝓝 (12 * C)) := tendsto_const_nhds
  have hscaled := hconst.mul hprimitive
  refine hscaled.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with epsilon hepsilon
  have hepsilon' : epsilon ≠ 0 := ne_of_gt hepsilon
  rw [f075LogTailMass, Real.log_div hh.ne' hepsilon']
  ring

/-- The original 3+1 six-integral logarithmic tail budget also vanishes,
because its six rank-3/4/5 terms are bounded by twelve rank-five copies. -/
theorem f075_raw_rev2_six_scalar_tail_tendsto_zero
    (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h) :
    Tendsto
      (fun epsilon : ℝ =>
        3 * (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon) +
          (C * f075LogTailMass 3 h epsilon +
             C * f075LogTailMass 4 h epsilon +
             C * f075LogTailMass 5 h epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < h := by
    have hn : Set.Iio h ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hh
    exact Filter.Eventually.filter_mono inf_le_left hn
  have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon :=
    eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ 3 * (C * f075LogTailMass 3 h epsilon +
               C * f075LogTailMass 4 h epsilon +
               C * f075LogTailMass 5 h epsilon) +
            (C * f075LogTailMass 3 h epsilon +
               C * f075LogTailMass 4 h epsilon +
               C * f075LogTailMass 5 h epsilon) := by
    filter_upwards [hsmall, hpos] with epsilon heps hpos
    have hcut : epsilon ≤ h := le_of_lt heps
    have h3 := f075LogTailMass_nonneg 3 hpos hcut
    have h4 := f075LogTailMass_nonneg 4 hpos hcut
    have h5 := f075LogTailMass_nonneg 5 hpos hcut
    positivity
  have hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      3 * (C * f075LogTailMass 3 h epsilon +
           C * f075LogTailMass 4 h epsilon +
           C * f075LogTailMass 5 h epsilon) +
        (C * f075LogTailMass 3 h epsilon +
           C * f075LogTailMass 4 h epsilon +
           C * f075LogTailMass 5 h epsilon) ≤
        12 * C * f075LogTailMass 5 h epsilon := by
    filter_upwards [hsmall, hpos] with epsilon heps hpos
    have hcut : epsilon ≤ h := le_of_lt heps
    let L : ℝ := Real.log (h / epsilon)
    have hL : 0 ≤ L := by
      dsimp [L]
      apply Real.log_nonneg
      exact (le_div_iff₀ hpos).2 hcut
    have hpoly := f075_six_log_tail_weighted_bound
      (C := C) (epsilon := epsilon) (L := L) hC (le_of_lt hpos) hL
    calc
      _ = 3 * (C * epsilon * f075LogTailPolynomial 3 L +
              C * epsilon * f075LogTailPolynomial 4 L +
              C * epsilon * f075LogTailPolynomial 5 L) +
            (C * epsilon * f075LogTailPolynomial 3 L +
              C * epsilon * f075LogTailPolynomial 4 L +
              C * epsilon * f075LogTailPolynomial 5 L) := by
          simp [f075LogTailMass, L]
          ring
      _ ≤ 12 * C * epsilon * f075LogTailPolynomial 5 L := hpoly
      _ = 12 * C * f075LogTailMass 5 h epsilon := by
          rw [f075LogTailMass]
          simp [L]
          ring
  exact squeeze_zero' hnonneg hbound
    (f075_raw_rev2_rank_five_scalar_tail_tendsto_zero C h hh)



/-- The genuine ordered one-coordinate tail integral in all six original
3+1 slots vanishes. Each term is first identified with its exact logarithmic
mass by the improper-integral theorem, then the common rank-five majorant
pays the complete weighted sum. -/
theorem f075_raw_rev2_six_ordered_tail_tendsto_zero
    (C h : ℝ) (hC : 0 ≤ C) (hh : 0 < h) :
    Tendsto
      (fun epsilon : ℝ =>
        3 * (C * f075OrderedTailIntegral 2 h epsilon +
             C * f075OrderedTailIntegral 3 h epsilon +
             C * f075OrderedTailIntegral 4 h epsilon) +
          (C * f075OrderedTailIntegral 2 h epsilon +
             C * f075OrderedTailIntegral 3 h epsilon +
             C * f075OrderedTailIntegral 4 h epsilon))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon ≤ h := by
    have hn : Set.Iio h ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hh
    exact Filter.Eventually.filter_mono inf_le_left hn
  have hpos : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon :=
    eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))
  have hscalar := f075_raw_rev2_six_scalar_tail_tendsto_zero C h hC hh
  refine hscalar.congr' ?_
  filter_upwards [hsmall, hpos] with epsilon hcut hepsilon
  have h2 := f075_orderedTailIntegral_exact 2 hepsilon hcut
  have h3 := f075_orderedTailIntegral_exact 3 hepsilon hcut
  have h4 := f075_orderedTailIntegral_exact 4 hepsilon hcut
  simp [h2, h3, h4]


end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_rank_five_scalar_tail_tendsto_zero
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_six_scalar_tail_tendsto_zero

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_six_ordered_tail_tendsto_zero
