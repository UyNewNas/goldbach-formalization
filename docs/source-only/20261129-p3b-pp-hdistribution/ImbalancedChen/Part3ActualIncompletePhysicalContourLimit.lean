import ImbalancedChen.Part3ActualIncompleteResidualContour
import ImbalancedChen.Part3ActualIncompleteContinuousGram
import ImbalancedChen.Part3ActualIncompleteEisensteinGram

/-! The actual finite contour has its original physical Gram limit, with
the continuous and residual components carrying their original measures. -/
namespace ImbalancedChen.Part3.ActualIncompleteResidualContour20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Interval
open OriginalFrameZeroSeedMellin20261027 SmoothZeroHeightSeedProfiles20261026b
open Gamma0ActualConstantMode20261025a AllNormalizedCuspAnnihilator20261026b
open ActualIncompleteEisensteinGram20261110 ActualIncompleteCriticalColumns20261110
open ActualIncompleteContinuousGram20261110

/-- The finite-height error has a limit fixed by the original spatial
Gram, the correctly normalized physical continuous product and the
actual residual projection. Closing the remaining contour requires its
tending to zero. -/
theorem physical_contour_limit (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) :
    let V := frameZeroSeedL2 N (NeZero.pos N) h ψ.toHeightSeed
    let W := frameZeroSeedL2 N (NeZero.pos N) g φ.toHeightSeed
    Tendsto (fun T : ℝ => (2*Real.pi)⁻¹ • edge N g h ψ φ T) atTop
      (𝓝 ((4*Real.pi)⁻¹ • (∫ t : ℝ,physicalProduct N h g ψ φ t) -
        inner ℂ V W + inner ℂ V ((ℂ ∙ constantL2 N).starProjection W))) := by
  have A := initial_spatial_gram N h g ψ φ (3/2) (by norm_num)
  have J := gram_critical_integrable N g h ψ φ
  have L := intervalIntegral_tendsto_integral J (tendsto_neg_atTop_atBot) (tendsto_id (α := ℝ))
  have R := intervalIntegral_tendsto_integral A.1 (tendsto_neg_atTop_atBot) (tendsto_id (α := ℝ))
  have v : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have H := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp v)
  have Q := ((L.sub R).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul H) :
    Tendsto (fun T : ℝ => residue N ψ φ*(4*(Real.arctan (2*T) : ℂ))) atTop _)).const_smul ((2*Real.pi)⁻¹ : ℝ)
  simp only [finite_contour,full_line_normalization,A.2,← residue_is_physical]
  simp only [id_eq] at Q
  convert Q using 1
  apply congrArg nhds
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

end
end ImbalancedChen.Part3.ActualIncompleteResidualContour20261110
