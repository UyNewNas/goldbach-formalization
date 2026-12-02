import ImbalancedChen.Part3ActualExceptionalLiteralTransform
import ImbalancedChen.Part3ZExceptionalThresholdGeometry

/-! The actual exceptional opposite-sign transform with the fixed-level
A weight and averaged-level J threshold in the original physical variables. -/
namespace ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202

noncomputable section
open ActualExceptionalLiteralK20261202 (theta)
open ActualOppositeBesselTransform20261112 (kTransform)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open ImbalancedChen.P3ZExceptionalParameter (tau tau_nonneg tau_le_seven_thirtyseconds)
open ImbalancedChen.P3ZExceptionalThresholdGeometry
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

private theorem square_weight_split {X X₀ exponent : ℝ}
    (hX : 0 ≤ X) (hX₀ : 1 ≤ X₀) (he : 0 ≤ exponent) :
    ((1 + X) ^ exponent) ^ 2 ≤
      X₀ ^ exponent * ((1 + X / Real.sqrt X₀) ^ 2) ^ exponent := by
  have hX₀p : 0 < X₀ := zero_lt_one.trans_le hX₀
  have hrp : 0 < Real.sqrt X₀ := Real.sqrt_pos.mpr hX₀p
  have hr2 : Real.sqrt X₀ ^ 2 = X₀ := Real.sq_sqrt hX₀p.le
  have hr1 : 1 ≤ Real.sqrt X₀ := by
    nlinarith [Real.sqrt_nonneg X₀]
  have heq : X₀ * (1 + X / Real.sqrt X₀) ^ 2 = (Real.sqrt X₀ + X) ^ 2 := by
    have hm : Real.sqrt X₀ * (1 + X / Real.sqrt X₀) = Real.sqrt X₀ + X := by
      field_simp [hrp.ne']
    calc
      _ = (Real.sqrt X₀ * (1 + X / Real.sqrt X₀)) ^ 2 := by rw [mul_pow, hr2]
      _ = _ := by rw [hm]
  have hbase : (1 + X) ^ 2 ≤ X₀ * (1 + X / Real.sqrt X₀) ^ 2 := by
    rw [heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hX]
  have hpower : ((1 + X) ^ exponent) ^ 2 = ((1 + X) ^ 2) ^ exponent := by
    calc
      _ = (1 + X) ^ (exponent * (2 : ℝ)) :=
        (Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + X) exponent 2).symm
      _ = (1 + X) ^ ((2 : ℝ) * exponent) := by congr 1; ring
      _ = _ := Real.rpow_natCast_mul (by positivity : 0 ≤ 1 + X) 2 exponent
  rw [hpower, ← Real.mul_rpow hX₀p.le (sq_nonneg _)]
  exact Real.rpow_le_rpow (sq_nonneg _) hbase he

/-- Apply the exact A/J square weights to the literal B15 compact test
and its original K transform, at native order tau/2. The input lower
bound on lambda is the separate spectral input. -/
theorem literal_transform_sq_le_AJ_weights (ell : D4 → ℤ) {A V U Z C nu lambda : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hU : 0 < U) (hZ : 0 < Z) (hC : 0 < C)
    (hnu : 0 < nu) (hlambda : (975 : ℝ) / 4096 ≤ lambda) :
    let Y₀ := spectralScale A V U Z C
    let L := U / nu
    ‖kTransform ((tau lambda : ℂ) / 2) (spectralTest ell Y₀)‖ ^ 2 ≤
      transformBudget Y₀ ^ 2 * (1 + Z / L) ^ tau lambda *
        max 1 (ratioBound A nu L V Z C ^ theta) * threshold V Z ^ tau lambda := by
  intro Y₀ L
  have hL : 0 < L := div_pos hU hnu
  have hY : 0 < Y₀ := actual_spectralScale_pos hA hV hU hZ hC
  have hUeq : U = nu * L := by
    dsimp only [L]
    field_simp [hnu.ne']
  have ht : |tau lambda| ≤ theta := by
    rw [abs_of_nonneg (tau_nonneg lambda)]
    exact tau_le_seven_thirtyseconds hlambda
  have hbound := literal_exceptional_transform_le_power ell hY ht
  rw [abs_of_nonneg (tau_nonneg lambda)] at hbound
  have hsquare : ‖kTransform ((tau lambda : ℂ) / 2) (spectralTest ell Y₀)‖ ^ 2 ≤
      transformBudget Y₀ ^ 2 * ((1 + 1 / Y₀) ^ tau lambda) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hsplit := square_weight_split (X := 1 / Y₀) (X₀ := 1 + Z / L)
    (by positivity) (by linarith [div_nonneg hZ.le hL.le]) (tau_nonneg lambda)
  have hweight : (1 + 1 / Y₀ / Real.sqrt (1 + Z / L)) ^ 2 =
      spectralWeight A V (nu * L) Z C L := by
    change (1 + 1 / spectralScale A V U Z C / Real.sqrt (1 + Z / L)) ^ 2 = _
    rw [congrArg (fun u => spectralScale A V u Z C) hUeq]
    rfl
  rw [hweight] at hsplit
  have hj := spectral_tau_weight_le hA hV hnu hL hZ hC hlambda
  calc
    _ ≤ transformBudget Y₀ ^ 2 * ((1 + 1 / Y₀) ^ tau lambda) ^ 2 := hsquare
    _ ≤ transformBudget Y₀ ^ 2 *
        ((1 + Z / L) ^ tau lambda * spectralWeight A V (nu * L) Z C L ^ tau lambda) :=
      mul_le_mul_of_nonneg_left hsplit (sq_nonneg _)
    _ ≤ transformBudget Y₀ ^ 2 *
        ((1 + Z / L) ^ tau lambda *
          (max 1 (ratioBound A nu L V Z C ^ theta) * threshold V Z ^ tau lambda)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
    _ = _ := by ring

end
end ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202
