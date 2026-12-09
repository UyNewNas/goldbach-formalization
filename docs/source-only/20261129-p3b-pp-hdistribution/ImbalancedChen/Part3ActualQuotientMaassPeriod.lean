import ImbalancedChen.Part3ActualMaassBasisFourierRows

namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open Gamma0QuotientCellPushforward20261025a
open Gamma0GeneralCuspUnitPeriod20261025a
open ActualCuspFourierSectionSourceOnly
open NormalizedCuspHighTailMeasure20261026b NormalizedCuspCompactQuotientLp20261026b
open MaassWeightedCoordinateL220261024zz
open CanonicalTensorHyperbolicLaplacianForm20261024z
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- Periodicity of the actual quotient representative is automatic in the
normalized frame, not an extra assumption on a Maass eigenfunction. -/
theorem actual_quotient_cusp_chart_periodic
    (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (x y : ℝ) (hy : 0 < y) :
    chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x+1,y) =
      chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x,y) := by
  have hper := normalizedTrace_periodic N hN g (U ∘ orbitProjection N)
    (fun a ha p => congrArg U (orbitProjection_smul N ⟨a,ha⟩ p)) y hy x
  have hxy : (x,y) ∈ upperChart := hy
  have hxy' : (x+1,y) ∈ upperChart := hy
  simp only [chartPullback, dif_pos hxy, dif_pos hxy', Function.comp_apply,
    normalizedCuspQuotientMap, frameAction] 
  unfold normalizedTrace horizontal at hper
  simp only [Function.comp_apply] at hper
  have hx (a : ℝ) : (⟨⟨a,y⟩,hy⟩ : ℍ) =
      ⟨(a : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ := by
    apply UpperHalfPlane.ext
    simp [Complex.mk_eq_add_mul_I]
  rw [hx (x+1), hx x]
  exact hper

/-- The exact B15 Fourier rows need no separate horizontal periodicity
hypothesis; the actual quotient geometry pays it. -/
theorem actual_maass_basis_fourier_rows_of_quotient
    {ι : Type*} (z : ℕ) [NeZero z]
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (hu : ∀ r one, ContDiffOn ℝ 2
      (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one))) upperDomain)
    (hPDE : ∀ r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p +
          partialY (partialY (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p) =
        (lambda r : ℂ) *
          chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
      ∀ r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one) (U r) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R one r m :=
  actual_maass_basis_fourier_rows z lambda U hU hu
    (fun r one x y hy => actual_quotient_cusp_chart_periodic z (NeZero.pos z) (originalFrame one) (U r) x y hy) hPDE

end
end ImbalancedChen.Part3.M001
