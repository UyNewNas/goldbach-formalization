import ImbalancedChen.ActualThirdOriginalLocalCurvature
import ImbalancedChen.P5OriginalLowerGainFullLimit

/-! The affine third-coordinate integral used in the numerical certificate
for the original lower gain `num:third-lower-gain`. The primitive uses the
same normalized Suzuki numerator as the ordinary lower sieve. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set MeasureTheory OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalLowerCompactStartCapConstructor (CompactStart)

private theorem upperFiber_integral {d b l r : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hlr : l ≤ r) (harg : 2 < d / r + b) :
    IntervalIntegrable (fun z => upper (d / z + b - 1) / z ^ 2) volume l r ∧
      (∫ z in l..r, upper (d / z + b - 1) / z ^ 2) =
        (L (d / l + b) - L (d / r + b)) / d := by
  have hdomain (z : ℝ) (hz : z ∈ uIcc l r) : 0 < z ∧ 2 < d / z + b := by
    rw [uIcc_of_le hlr] at hz
    have hz0 := hl.trans_le hz.1
    exact ⟨hz0, harg.trans_le (add_le_add_left
      (div_le_div_of_nonneg_left hd.le hz0 hz.2) _)⟩
  have hcont : ContinuousOn (fun z => upper (d / z + b - 1) / z ^ 2) (uIcc l r) := by
    intro z hz
    obtain ⟨hz0, hs⟩ := hdomain z hz
    have hs1 : 1 < d / z + b - 1 := by linarith only [hs]
    have hUpper : ContinuousAt upper (d / z + b - 1) := by
      by_cases h : 2 < d / z + b - 1
      · exact continuousAt_upper h
      · exact (hasDerivAt_upper_base hs1 (by linarith only [not_lt.mp h])).continuousAt
    have hArg : ContinuousAt (fun u : ℝ => d / u + b - 1) z := by
      exact ((continuousAt_const.div continuousAt_id hz0.ne').add continuousAt_const).sub
        continuousAt_const
    have hComp : ContinuousAt (fun u : ℝ => upper (d / u + b - 1)) z :=
      hUpper.comp (f := fun u : ℝ => d / u + b - 1) hArg
    exact (hComp.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hz0.ne')).continuousWithinAt
  have hint : IntervalIntegrable (fun z => upper (d / z + b - 1) / z ^ 2) volume l r :=
    hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hderiv (z : ℝ) (hz : z ∈ uIcc l r) :
      HasDerivAt (fun u => -L (d / u + b) / d) (upper (d / z + b - 1) / z ^ 2) z := by
    obtain ⟨hz0, hs⟩ := hdomain z hz
    have hq := ((hasDerivAt_const z d).fun_div (hasDerivAt_id z) hz0.ne').add_const b
    have hf := (((hasDerivAt_L hs).comp z hq).neg).div_const d
    apply hf.congr_deriv
    simp only [id_eq, zero_mul, mul_one, zero_sub]
    field_simp [hd.ne', hz0.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The producer's two directed numerator differences before multiplication
by the outer logarithmic mass. The old cap has no third-coordinate slope;
`b` is the new cap's slope after subtracting that coordinate. -/
theorem lowerGainThree_affineFiber_integral {old new b l r : ℝ}
    (ho : 0 < old) (hn : 0 < new) (hl : 0 < l) (hlr : l ≤ r)
    (hos : 2 < old / r) (hns : 2 < new / r + b) :
    (∫ z in l..r, (upper (old / z - 1) - upper (new / z + b - 1)) / z ^ 2) =
      (L (old / l) - L (old / r)) / old -
        (L (new / l + b) - L (new / r + b)) / new := by
  obtain ⟨hoi, hoe⟩ := upperFiber_integral (b := 0) ho hl hlr (by simpa only [add_zero] using hos)
  simp only [add_zero] at hoi hoe
  obtain ⟨hni, hne⟩ := upperFiber_integral hn hl hlr hns
  simp only [sub_div, intervalIntegral.integral_sub hoi hni, hoe, hne]

/-- Independent directed corners for a constant-core slab. The first
intercept is evaluated at its upper bound and the second at its lower bound.
The normalized Rosser factors and the third-coordinate weight are unchanged. -/
theorem lowerGainThree_affineFiber_lower_of_corners
    {old new oldCorner newCorner b l r : ℝ}
    (ho : 0 < old) (hn : 0 < newCorner) (hl : 0 < l) (hlr : l ≤ r)
    (hold : old ≤ oldCorner) (hnew : newCorner ≤ new)
    (hos : 2 < old / r) (hns : 2 < newCorner / r + b) :
    (L (oldCorner / l) - L (oldCorner / r)) / oldCorner -
        (L (newCorner / l + b) - L (newCorner / r + b)) / newCorner ≤
      ∫ z in l..r, (upper (old / z - 1) - upper (new / z + b - 1)) / z ^ 2 := by
  have hr := hl.trans_le hlr
  have hoc := ho.trans_le hold
  have hna := hn.trans_le hnew
  have hos' := hos.trans_le (div_le_div_of_nonneg_right hold hr.le)
  have hns' := hns.trans_le (add_le_add_left (div_le_div_of_nonneg_right hnew hr.le) b)
  rw [← lowerGainThree_affineFiber_integral hoc hn hl hlr hos' hns]
  have hOldI := (upperFiber_integral (b := 0) ho hl hlr
    (by simpa only [add_zero] using hos)).1
  have hOldCornerI := (upperFiber_integral (b := 0) hoc hl hlr
    (by simpa only [add_zero] using hos')).1
  simp only [add_zero] at hOldI hOldCornerI
  simp only [sub_div]
  apply intervalIntegral.integral_mono_on hlr
    (hOldCornerI.sub (upperFiber_integral hn hl hlr hns).1)
    (hOldI.sub (upperFiber_integral hna hl hlr hns').1)
  intro z hz
  have hz0 := hl.trans_le hz.1
  have hol := hos.trans_le (div_le_div_of_nonneg_left ho.le hz0 hz.2)
  have hnl := hns.trans_le (add_le_add_left
    (div_le_div_of_nonneg_left hn.le hz0 hz.2) b)
  have hop := div_le_div_of_nonneg_right hold hz0.le
  have hnp := add_le_add_left (div_le_div_of_nonneg_right hnew hz0.le) b
  have hUpperOld := upper_antitone_gt_one
    (show old / z - 1 ∈ Ioi (1 : ℝ) by
      change 1 < old / z - 1
      linarith only [hol])
    (show oldCorner / z - 1 ∈ Ioi (1 : ℝ) by
      change 1 < oldCorner / z - 1
      linarith only [hol.trans_le hop])
    (sub_le_sub_right hop 1)
  have hUpperNew := upper_antitone_gt_one
    (show newCorner / z + b - 1 ∈ Ioi (1 : ℝ) by
      change 1 < newCorner / z + b - 1
      linarith only [hnl])
    (show new / z + b - 1 ∈ Ioi (1 : ℝ) by
      change 1 < new / z + b - 1
      linarith only [hnl.trans_le hnp])
    (sub_le_sub_right hnp 1)
  exact sub_le_sub (div_le_div_of_nonneg_right hUpperOld (sq_nonneg z))
    (div_le_div_of_nonneg_right hUpperNew (sq_nonneg z))

/-- A certified affine cap gives a lower bound on the corresponding slice
of the same retained history used in the full third-gain integral. -/
theorem lowerGainThree_affineFiber_le_ideal (S : CompactStart)
    {x y new b l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hry : r < y) (hyx : y < x)
    (hhist : x + 3 * y < (249 / 448 : ℝ)) (hn : 0 < new) (hns : 2 < new / r + b)
    (hcap : ∀ z ∈ Icc l r, x + y + new + b * z ≤ lowerGainIdealThird S ![x, y, z]) :
    (4 / (x * y)) *
        (∫ z in l..r, (upper (((249 / 448 : ℝ) - x - y) / z - 1) -
          upper (new / z + b - 1)) / z ^ 2) ≤
      ∫ z in l..r, lowerGainIdealThreeKernel S ![x, y, z] := by
  let old : ℝ := 249 / 448 - x - y
  let cap (z : ℝ) := lowerGainIdealThird S ![x, y, z]
  let exactArgument (z : ℝ) := (cap z - (x + y + z)) / z
  have hr := hl.trans_le hlr
  have hy := hr.trans hry
  have hx := hy.trans hyx
  have ho : 0 < old := by dsimp [old]; linarith only [hhist, hy]
  have hos : 2 < old / r := by
    apply (lt_div_iff₀ hr).mpr
    dsimp [old]
    linarith only [hhist, hry]
  have hOld z (hz : z ∈ Icc l r) : 1 < old / z - 1 := by
    have h := hos.trans_le (div_le_div_of_nonneg_left ho.le (hl.trans_le hz.1) hz.2)
    linarith only [h]
  have hNew z (hz : z ∈ Icc l r) : 1 < new / z + b - 1 := by
    have h := hns.trans_le (add_le_add_left
      (div_le_div_of_nonneg_left hn.le (hl.trans_le hz.1) hz.2) b)
    linarith only [h]
  have hArg z (hz : z ∈ Icc l r) : new / z + b - 1 ≤ exactArgument z := by
    have hz0 := hl.trans_le hz.1
    calc
      _ = (new + (b - 1) * z) / z := by field_simp [hz0.ne']; ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hz0).mpr (by
        dsimp [cap]
        linarith only [hcap z hz])
  have hEq z (hz : z ∈ Icc l r) :
      lowerGainIdealThreeKernel S ![x, y, z] = 4 / (x * y) *
        ((upper (old / z - 1) - upper (exactArgument z)) / z ^ 2) := by
    have hz0 := hl.trans_le hz.1
    have ht : StrictAnti (![x, y, z] : Fin 3 → ℝ) := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · exact hyx
      · exact hz.2.trans_lt hry
    rw [lowerGainIdealThreeKernel_eq_of_history S ⟨ht, hhist⟩ hz0, Fin.sum_univ_three]
    change 4 / (x * y) * ((upper ((249 / 448 - (x + y + z)) / z) -
      upper (exactArgument z)) / z ^ 2) = _
    rw [show ((249 / 448 : ℝ) - (x + y + z)) / z = old / z - 1 by
      dsimp [old]; field_simp [hz0.ne']; ring]
  have hUpper : ContinuousOn upper (Ioi (1 : ℝ)) := by
    apply ((P1FourthNearOneKernel.continuousOn_closedUpper.mono Ioi_subset_Ici_self).div_const A).congr
    intro t ht
    exact congrArg (fun c => c / A) (P1FourthNearOneKernel.closedUpper_eq_actual ht).symm
  have hCap : Continuous cap := (continuous_lowerGainIdealThird S).comp (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id)
  have hOldArg : ContinuousOn (fun z : ℝ => old / z - 1) (Icc l r) :=
    (continuousOn_const.div continuousOn_id (fun _ hz => (hl.trans_le hz.1).ne')).sub
      continuousOn_const
  have hExactArg : ContinuousOn exactArgument (Icc l r) := by
    apply (hCap.continuousOn.sub _).div continuousOn_id (fun _ hz => (hl.trans_le hz.1).ne')
    exact (continuous_const.add continuous_id).continuousOn
  have hActual : ContinuousOn (fun z => lowerGainIdealThreeKernel S ![x, y, z]) (Icc l r) := by
    apply (continuousOn_const.mul (((hUpper.comp hOldArg hOld).sub
      (hUpper.comp hExactArg (fun z hz => (hNew z hz).trans_le (hArg z hz)))).div
        (continuousOn_id.pow 2) (fun _ hz => pow_ne_zero 2 (hl.trans_le hz.1).ne'))).congr
    exact hEq
  rw [← intervalIntegral.integral_const_mul]
  have hOldI := (upperFiber_integral (b := 0) ho hl hlr (by simpa only [add_zero] using hos)).1
  simp only [add_zero] at hOldI
  have hNewI := (upperFiber_integral hn hl hlr hns).1
  apply intervalIntegral.integral_mono_on hlr
    (by
      change IntervalIntegrable (fun z => 4 / (x * y) *
        ((upper (old / z - 1) - upper (new / z + b - 1)) / z ^ 2)) volume l r
      simpa only [sub_div] using (hOldI.sub hNewI).const_mul (4 / (x * y)))
    (by rw [← uIcc_of_le hlr] at hActual; exact hActual.intervalIntegrable)
  intro z hz
  rw [hEq z hz]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (sq_nonneg z)
  exact sub_le_sub_left (upper_antitone_gt_one (hNew z hz)
    ((hNew z hz).trans_le (hArg z hz)) (hArg z hz)) _

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
