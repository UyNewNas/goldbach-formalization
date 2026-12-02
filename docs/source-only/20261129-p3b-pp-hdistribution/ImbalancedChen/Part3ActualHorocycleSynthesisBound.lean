import ImbalancedChen.Part3ActualZeroModeSpatialGram
import ImbalancedChen.Part3ActualContinuousCenteredClosure
import ImbalancedChen.Part3ActualReflectedHorocycleWave
import ImbalancedChen.Part3ActualIncompleteContinuousGram
import Batteries.Tactic.OpenPrivate

/-! The original residual-free synthesis estimate on the centered generators. -/
namespace ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane BigOperators FourierTransform SchwartzMap
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b
open AngularFourierUnitary20261026b HeightMellinUnitary20261026b
open CompactHeightMellinInversion20261027 ActualIncompleteCriticalColumns20261110
open ActualIncompleteContinuousGram20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalScatteringUnitarity20261110 ActualCharacterCuspExpansion20261110
open ActualCriticalCuspEvaluation20261110 ActualZeroModeSpatialGram20261112
open private reflected_memLp reflectedValue from ImbalancedChen.Part3ActualReflectedHorocycleWave

open scoped Classical in
/-- The actual centered Gram evaluated as an angular Hilbert pairing.
The full-cusp, full-line dt/(4π) Gram is used before the two reflected
halves are placed in the single Mellin channel. -/
theorem centered_cross (N : ℕ) [NeZero N] (h g : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) :
    inner ℂ (centeredSeed N h ψ) (centeredSeed N g φ) =
      inner ℂ ((if frameIndex N g=frameIndex N h then waveVector ψ else 0)+
        reflectedVector N (frameIndex N g) (frameIndex N h) ψ) (waveVector φ) := by
  classical
  have H := spatial_gram N h g ψ φ
  dsimp only at H
  rw [full_line_normalization] at H
  rw [centeredSeed,centeredSeed,centered_inner, H,add_sub_cancel_right,
    ← angularMeasure_integral,L2.inner_def]
  apply integral_congr_ae
  let b := frameIndex N g
  let c := frameIndex N h
  have W := waveVector_ae ψ
  have J := waveVector_ae φ
  have R := (reflected_memLp N b c ψ).coeFn_toLp
  by_cases e : frameIndex N g=frameIndex N h
  · rw [if_pos e]
    filter_upwards [W,J,R,Lp.coeFn_add (waveVector ψ) (reflectedVector N b c ψ)] with t hw hj hr ha
    rw [gram_critical_eq,boundaryColumn,if_pos e]
    change _ = inner ℂ ((waveVector ψ+reflectedVector N b c ψ) t) (waveVector φ t)
    rw [ha,hj]
    simp only [Pi.add_apply,RCLike.inner_apply',← Complex.star_def,hw,
      show reflectedVector N b c ψ t = _ from hr,reflectedValue,star_add,star_mul,star_star,b,c]
    ring
  · rw [if_neg e,zero_add]
    filter_upwards [J,R] with t hj hr
    rw [gram_critical_eq,boundaryColumn,if_neg e,zero_add]
    change _ = inner ℂ (reflectedVector N b c ψ t) (waveVector φ t)
    simp only [RCLike.inner_apply',← Complex.star_def,hj,show reflectedVector N b c ψ t = _ from hr,
      reflectedValue,star_mul,star_star,b,c]
    ring

theorem centered_bound (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (ψ : SmoothHeightSeed) :
    ‖centeredSeed N g ψ‖ ≤ Real.sqrt 2*‖logVector ψ‖ := by
  let W := waveVector ψ
  let R := reflectedVector N (frameIndex N g) (frameIndex N g) ψ
  have H := centered_cross N g g ψ ψ
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at H
  have T : ‖centeredSeed N g ψ‖^2 ≤ (‖W‖+‖R‖)*‖W‖ := by
    calc
      _ = ‖inner ℂ (W+R) W‖ := by
        rw [← H, norm_pow]
        change ‖centeredSeed N g ψ‖ ^ 2 = ‖(‖centeredSeed N g ψ‖ : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg W))
  have L : ‖R‖ ≤ ‖W‖ := reflected_norm_le _ _ _ _
  have nw : ‖W‖ = ‖logVector ψ‖ := angularFourierUnitary.norm_map _
  have hadd : ‖W‖ + ‖R‖ ≤ ‖W‖ + ‖W‖ := add_le_add_right L ‖W‖
  have T' := T.trans (mul_le_mul_of_nonneg_right hadd (norm_nonneg W))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),← nw]
  nlinarith only [T']

end
end ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112
