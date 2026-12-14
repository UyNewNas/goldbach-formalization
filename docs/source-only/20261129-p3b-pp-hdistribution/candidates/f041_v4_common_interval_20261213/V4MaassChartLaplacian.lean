import V4MaassActualTransfer
import ImbalancedChen.Part3ActualMaassFourierODE

/-! F041.M.pde: the real product chart has exactly the two directions
used in the original Fourier equation. No analytic estimates are added. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set Filter Complex
open scoped Topology Laplacian
open ActualMaassFourierODE20261026a

private theorem v4_chart_second_direction
    {F : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ 2 F upperDomain)
    (z : ℂ) (hz : z ∈ v4UpperDomainC) (v : ℂ) :
    bilinearIteratedFDerivTwo ℝ (F ∘ Complex.equivRealProdCLM) z v v =
      fderiv ℝ (fun p => fderiv ℝ F p (Complex.equivRealProdCLM v))
        (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM v) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  let G : ℂ → ℂ := F ∘ L
  have hm : MapsTo L v4UpperDomainC upperDomain := by
    intro w hw
    exact hw
  have hG : ContDiffOn ℝ 2 G v4UpperDomainC :=
    hF.comp L.contDiff.contDiffOn hm
  have hD : DifferentiableAt ℝ (fderiv ℝ G) z :=
    ((hG.fderiv_of_isOpen v4UpperDomainC_isOpen (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (v4UpperDomainC_isOpen.mem_nhds hz)
  have hF1 : DifferentiableOn ℝ F upperDomain := hF.differentiableOn (by norm_num)
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) (L z) :=
    ((hF.fderiv_of_isOpen upperDomain_isOpen (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (upperDomain_isOpen.mem_nhds (hm hz))
  have hnear : (fun w => fderiv ℝ G w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ F (L w) (L v)) := by
    filter_upwards [v4UpperDomainC_isOpen.mem_nhds hz] with w hw
    change fderiv ℝ (F ∘ L) w v = _
    rw [fderiv_comp w (hF1.differentiableAt (upperDomain_isOpen.mem_nhds (hm hw)))
      L.differentiableAt, L.fderiv]
    rfl
  have hleft : fderiv ℝ (fun w => fderiv ℝ G w v) z v =
      bilinearIteratedFDerivTwo ℝ G z v v := by
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    simp [bilinearIteratedFDerivTwo]
  have hright : DifferentiableAt ℝ (fun p => fderiv ℝ F p (L v)) (L z) :=
    (hF2.hasFDerivAt.clm_apply (hasFDerivAt_const (x := L z) (L v))).differentiableAt
  change bilinearIteratedFDerivTwo ℝ G z v v =
    fderiv ℝ (fun p => fderiv ℝ F p (L v)) (L z) (L v)
  rw [← hleft, hnear.fderiv_eq]
  change fderiv ℝ ((fun p => fderiv ℝ F p (L v)) ∘ L) z v = _
  rw [fderiv_comp z hright L.differentiableAt, L.fderiv]
  rfl

theorem v4_complex_chart_laplacian
    {F : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ 2 F upperDomain)
    (z : ℂ) (hz : z ∈ v4UpperDomainC) :
    Δ (F ∘ Complex.equivRealProdCLM) z =
      partialX (partialX F) (z.re,z.im) + partialY (partialY F) (z.re,z.im) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rw [v4_chart_second_direction hF z hz 1, v4_chart_second_direction hF z hz I]
  rfl

#print axioms v4_complex_chart_laplacian
end
end ImbalancedChen.Part3.M001
