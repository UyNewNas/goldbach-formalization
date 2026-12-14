import V4MaassNativeChart
import V4MaassChartLaplacian

/-! F041.M.pde: the P24/P25 actual chart conclusions from the same
native quotient representative and its native differential equation.
The native representative and its equation remain explicit inputs. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set Filter Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped Topology UpperHalfPlane MatrixGroups Laplacian
open ActualMaassFourierODE20261026a
open MaassWeightedCoordinateL220261024zz
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspHighTailMeasure20261026b

private theorem v4_native_laplacian_congr
    {f g : ℂ → ℂ} (h : EqOn f g v4UpperDomainC)
    (z : ℂ) (hz : z ∈ v4UpperDomainC) :
    Δ f z = Δ g z := by
  have hD : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g := by
    filter_upwards [v4UpperDomainC_isOpen.mem_nhds hz] with w hw
    have hnear : f =ᶠ[𝓝 w] g := by
      filter_upwards [v4UpperDomainC_isOpen.mem_nhds hw] with t ht
      exact h ht
    exact hnear.fderiv_eq
  have hDD := hD.fderiv_eq (𝕜 := ℝ)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hDD]

/-- Same native quotient function, same eigenvalue, every actual frame.
No frame-specific regularity or PDE premise is needed. -/
theorem v4_actual_normalized_chart_maass
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (lambda : ℂ)
    (hU : ContDiffOn ℝ 2 (chartPullback (U ∘ orbitProjection N)) upperDomain)
    (hPDE : ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U ∘ orbitProjection N))) p +
         partialY (partialY (chartPullback (U ∘ orbitProjection N))) p) =
        lambda * chartPullback (U ∘ orbitProjection N) p) :
    ContDiffOn ℝ 2 (chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma))
        upperDomain ∧
    ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma))) p +
         partialY (partialY (chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma))) p) =
        lambda * chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma) p := by
  let f := v4NativeComplexChart (U ∘ orbitProjection N)
  let F := chartPullback (U ∘ normalizedCuspQuotientMap N hN gamma)
  let g := v4NormalizedMobius N hN gamma
  have hf : ContDiffOn ℝ 2 f v4UpperDomainC :=
    v4_nativeComplexChart_contDiffOn _ hU
  have hfpde : ∀ z ∈ v4UpperDomainC, -((z.im : ℂ)^2) * Δ f z = lambda * f z := by
    intro z hz
    change -((z.im : ℂ)^2) * Δ
        (chartPullback (U ∘ orbitProjection N) ∘ Complex.equivRealProdCLM) z =
      lambda * chartPullback (U ∘ orbitProjection N) (z.re,z.im)
    rw [v4_complex_chart_laplacian hU z hz]
    exact hPDE (z.re,z.im) hz
  have htransfer := v4_normalizedScaling_maass_transfer N hN gamma hf hfpde
  have hF : ContDiffOn ℝ 2 F upperDomain :=
    v4_actual_normalized_chart_contDiffOn N hN gamma U hU
  have heq : EqOn (F ∘ Complex.equivRealProdCLM) (f ∘ g) v4UpperDomainC := by
    intro z hz
    have h := v4_nativeChart_normalized_eqOn N hN gamma U
      (show Complex.equivRealProdCLM z ∈ upperDomain from hz)
    simpa only [F, f, g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨hF, ?_⟩
  intro p hp
  let z : ℂ := Complex.equivRealProdCLM.symm p
  have hz : z ∈ v4UpperDomainC := hp
  have hcoord := v4_complex_chart_laplacian hF z hz
  have hDelta := v4_native_laplacian_congr heq z hz
  have hval := heq hz
  have hmain := htransfer.2 z hz
  rw [← hDelta, ← hval, hcoord] at hmain
  change -(p.2 : ℂ)^2 *
    (partialX (partialX F) p + partialY (partialY F) p) = lambda * F p
  exact hmain

#print axioms v4_actual_normalized_chart_maass
end
end ImbalancedChen.Part3.M001
