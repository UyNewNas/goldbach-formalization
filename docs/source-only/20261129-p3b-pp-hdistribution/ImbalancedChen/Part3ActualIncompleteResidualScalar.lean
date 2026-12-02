import ImbalancedChen.Part3ActualIncompleteGramIntegrand
import ImbalancedChen.Part3ActualIncompleteMellinFactors
import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import ImbalancedChen.Part3ActualResidualVolumeNormalization

/-! The original compact Mellin Gram scalar on the moving physical cusp
family and its correctly normalized original pole at one. -/
namespace ImbalancedChen.Part3.ActualIncompleteResidualContour20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Interval
open ActualCharacterCuspExpansion20261110 ActualCriticalScatteringEntry20261110
open ActualResidualVolumeNormalization20261110
open OriginalFrameZeroSeedMellin20261027 Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b NativeCuspCompactMellinSynthesis20261027
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteEisensteinGram20261110
open ActualIncompleteMellinFactors20261110 CompactHeightMellinInversion20261027

def scalar (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (s : ℂ) : ℂ :=
  heightMellin φ.toHeightSeed s *
    ((if nativeFrameOrbit N h = nativeFrameOrbit N g then moment ψ.toHeightSeed s else 0) +
      continuedEntry N (NeZero.pos N) g h s*moment ψ.toHeightSeed (1-s))

theorem scalar_on_line (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (σ t : ℝ) :
    scalar N g h ψ φ (verticalParameter σ t) = gramIntegrand N g h ψ φ σ t := by
  have H : heightMellin φ.toHeightSeed (verticalParameter σ t) = mellinAngular φ σ t :=
    heightMellin_angular φ σ t
  simp only [scalar, gramIntegrand, H]

private theorem incomingMoment_entire (N : ℕ) [NeZero N] (g h : SL(2,ℤ))
    (ψ : SmoothHeightSeed) : Differentiable ℂ (fun s : ℂ =>
      if nativeFrameOrbit N h = nativeFrameOrbit N g then moment ψ.toHeightSeed s else 0) := by
  by_cases he : nativeFrameOrbit N h = nativeFrameOrbit N g
  · simpa only [if_pos he] using moment_entire ψ.toHeightSeed
  · simpa only [if_neg he] using (differentiable_const (0 : ℂ) : Differentiable ℂ (fun _ : ℂ => (0 : ℂ)))

private theorem scalar_regular (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed)
    {s : ℂ} (hs : 1/2 ≤ s.re) (h₁ : s ≠ 1) :
    DifferentiableAt ℂ (scalar N g h ψ φ) s := by
  have H := (continuedEntry_regularity N (NeZero.pos N) g h).2 s hs h₁
  have hw : DifferentiableAt ℂ (fun w : ℂ => moment ψ.toHeightSeed (1-w)) s :=
    (moment_entire ψ.toHeightSeed (1-s)).comp s (differentiableAt_id.const_sub 1)
  exact (heightMellin_entire φ.toHeightSeed s).mul
    ((incomingMoment_entire N g h ψ s).add (H.mul hw))

theorem scalar_pole (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) :
    Tendsto (fun s : ℂ => (s-1)*scalar N g h ψ φ s) (𝓝[≠] 1) (𝓝 (residue N ψ φ)) := by
  let V := fun s : ℂ => if nativeFrameOrbit N h = nativeFrameOrbit N g then moment ψ.toHeightSeed s else 0
  have v : Tendsto (fun s : ℂ => s-1) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ => s-1) (1 : ℂ) := by fun_prop
    simpa only [sub_self] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1)
  have P : Tendsto (heightMellin φ.toHeightSeed) (𝓝[≠] 1) (𝓝 (heightMellin φ.toHeightSeed 1)) :=
    (heightMellin_entire φ.toHeightSeed 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have J : Tendsto V (𝓝[≠] 1) (𝓝 (V 1)) :=
    (incomingMoment_entire N g h ψ 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have W : Tendsto (fun s : ℂ => moment ψ.toHeightSeed (1-s)) (𝓝[≠] 1) (𝓝 (moment ψ.toHeightSeed 0)) := by
    have hc : Continuous (fun s : ℂ => 1-s) := by fun_prop
    have ht : ContinuousAt (fun s : ℂ => moment ψ.toHeightSeed (1-s)) (1 : ℂ) :=
      ((moment_entire ψ.toHeightSeed).continuous.comp hc).continuousAt
    simpa only [sub_self] using ht.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1)
  have HP : Tendsto (fun s : ℂ => heightMellin φ.toHeightSeed s *
      ((s-1)*V s + ((s-1)*continuedEntry N (NeZero.pos N) g h s)*moment ψ.toHeightSeed (1-s)))
      (𝓝[≠] 1) (𝓝 (heightMellin φ.toHeightSeed 1 *
        (0*V 1 + ((actualVolume N : ℝ) : ℂ)⁻¹*moment ψ.toHeightSeed 0))) :=
    P.mul ((v.mul J).add ((entry_pole N g h).mul W))
  unfold residue
  simp only [zero_mul, zero_add] at HP
  apply HP.congr' (Eventually.of_forall (fun s => ?_))
  unfold scalar V
  ring

end
end ImbalancedChen.Part3.ActualIncompleteResidualContour20261110
