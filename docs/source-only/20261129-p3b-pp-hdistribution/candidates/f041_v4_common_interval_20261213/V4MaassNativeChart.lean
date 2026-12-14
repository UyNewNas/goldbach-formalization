import V4MaassActualTransfer
import ImbalancedChen.Part3ActualMaassFourierODE
import ImbalancedChen.Part3CanonicalHighStripRawEnergy
import ImbalancedChen.Part3NormalizedCuspHighTailMeasure

/-! F041.M.pde: connect the actual quotient chart to the complex covariance.
The level, frame, quotient projection, representative and eigenvalue are unchanged. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set Filter Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped Topology UpperHalfPlane MatrixGroups Laplacian
open ActualMaassFourierODE20261026a
open CanonicalTensorHyperbolicLaplacianForm20261024z
open MaassWeightedCoordinateL220261024zz
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspCompactQuotientLp20261026b
open NormalizedCuspHighTailMeasure20261026b

def v4NativeComplexChart (F : ℍ → ℂ) : ℂ → ℂ :=
  chartPullback F ∘ Complex.equivRealProdCLM

theorem v4_nativeComplexChart_at (F : ℍ → ℂ) (z : ℍ) :
    v4NativeComplexChart F z = F z := by
  exact chartPullback_at_upper F z

theorem v4_nativeComplexChart_contDiffOn (F : ℍ → ℂ)
    (hF : ContDiffOn ℝ 2 (chartPullback F) upperDomain) :
    ContDiffOn ℝ 2 (v4NativeComplexChart F) v4UpperDomainC := by
  apply hF.comp Complex.equivRealProdCLM.contDiff.contDiffOn
  intro z hz
  exact hz

theorem v4_nativeChart_normalized_eqOn
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) :
    EqOn (chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma))
      ((v4NativeComplexChart (U ∘ orbitProjection N) ∘
        v4NormalizedMobius N hN gamma) ∘ Complex.equivRealProdCLM.symm)
      upperDomain := by
  intro p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  have hz : Complex.equivRealProdCLM.symm p = (z : ℂ) := by rfl
  change chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma) p =
    v4NativeComplexChart (U ∘ orbitProjection N)
      (v4NormalizedMobius N hN gamma (Complex.equivRealProdCLM.symm p))
  rw [hz, v4_normalizedMobius_coe, v4_nativeComplexChart_at]
  have h := chartPullback_at_upper (U ∘ normalizedCuspQuotientMap N hN gamma) z
  exact h

/-- Native C² regularity on the original positive chart yields the required
regularity on every actual normalized cusp chart, without another smoothness
assumption on the frame. -/
theorem v4_actual_normalized_chart_contDiffOn
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ)
    (hU : ContDiffOn ℝ 2 (chartPullback (U ∘ orbitProjection N)) upperDomain) :
    ContDiffOn ℝ 2 (chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma))
      upperDomain := by
  have hf := v4_nativeComplexChart_contDiffOn (U ∘ orbitProjection N) hU
  have hg := (v4_normalizedMobius_contDiffOn N hN gamma).restrict_scalars ℝ
  have hcomp := hf.comp hg (v4_normalizedMobius_mapsTo N hN gamma)
  have hm : MapsTo Complex.equivRealProdCLM.symm upperDomain v4UpperDomainC := by
    intro p hp
    exact hp
  exact (hcomp.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn hm).congr
    (v4_nativeChart_normalized_eqOn N hN gamma U)

#print axioms v4_nativeComplexChart_at
#print axioms v4_nativeChart_normalized_eqOn
#print axioms v4_actual_normalized_chart_contDiffOn
end
end ImbalancedChen.Part3.M001
