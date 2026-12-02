import ImbalancedChen.Part3DirectionalSliceDerivatives
import ImbalancedChen.Part3ActualMaassFourierODE
import ImbalancedChen.Part3CanonicalHyperbolicChartMeasure

/-! The original Euclidean Laplacian in the native Maaß equation equals
the ordinary horizontal and vertical second derivatives on the positive chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace ImbalancedChen.Part3.ProductConvolutionSecondDerivatives20261026a

def euclideanLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Plane → F) : Plane → F :=
  directional xDirection (directional xDirection f) +
    directional yDirection (directional yDirection f)

end ImbalancedChen.Part3.ProductConvolutionSecondDerivatives20261026a

namespace ImbalancedChen.Part3.GammaActualEigenSmoothRepresentative20261026b

open ProductConvolutionSecondDerivatives20261026a
open CanonicalTensorHyperbolicLaplacianForm20261024z
open ActualMaassFourierODE20261026a

theorem positive_C2_laplacian_eq_slices (F : Plane → ℂ)
    (hF : ContDiffOn ℝ 2 F upperChart) (p : Plane) (hp : p ∈ upperChart) :
    euclideanLaplacian F p =
      deriv (deriv (fun t : ℝ => F (t,p.2))) p.1 +
        deriv (deriv (fun t : ℝ => F (p.1,t))) p.2 := by
  have hdF : DifferentiableOn ℝ F upperDomain := hF.differentiableOn (by norm_num)
  have hfunx : deriv (fun t : ℝ => F (t,p.2)) =
      fun t => partialX F (t,p.2) :=
    funext fun t => (horizontal_hasDerivAt hdF t hp).deriv
  have hfuny : deriv (fun t : ℝ => F (p.1,t)) =ᶠ[𝓝 p.2]
      fun t => partialY F (p.1,t) := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    exact (vertical_hasDerivAt hdF p.1 ht).deriv
  have hX : DifferentiableOn ℝ (partialX F) upperDomain :=
    (partialX_contDiffOn hF (k := 1) (by norm_num)).differentiableOn (by norm_num)
  have hY : DifferentiableOn ℝ (partialY F) upperDomain :=
    (partialY_contDiffOn hF (k := 1) (by norm_num)).differentiableOn (by norm_num)
  rw [hfunx, hfuny.deriv_eq]
  change partialX (partialX F) p + partialY (partialY F) p = _
  rw [(horizontal_hasDerivAt hX p.1 hp).deriv, (vertical_hasDerivAt hY p.1 hp).deriv]

end ImbalancedChen.Part3.GammaActualEigenSmoothRepresentative20261026b
