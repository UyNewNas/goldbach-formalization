import ImbalancedChen.Part3ActualRealMaassFourierGlobal
import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open ActualImaginaryMaassFourierK20261026b ActualRealMaassFourierK20261026a
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- The precise hFourier premise of the existing B15 consumer follows from
the original quotient representatives and their cusp-coordinate eigenfunction
equations. Both branches use the same U and lambda, not independent rows.
The actual eigenbasis and the original external trace and sieve bounds
are not supplied by this theorem. -/
theorem actual_maass_basis_fourier_rows
    {ι : Type*} (z : ℕ) [NeZero z]
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (hu : ∀ r one, ContDiffOn ℝ 2
      (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one))) upperDomain)
    (hp : ∀ r one x y, 0 < y →
      chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) (x+1,y) =
        chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) (x,y))
    (hPDE : ∀ r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p +
          partialY (partialY (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p) =
        (lambda r : ℂ) *
          chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
      ∀ r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one) (U r) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R one r m := by
  classical
  have hrow (r : ι) (one : Bool) (m : ℤ) (hm : m ≠ 0) :
      ∃ R : ℂ, ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one) (U r) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R := by
    by_cases hl : 1/4 ≤ lambda r
    · let t : ℝ := Real.sqrt (lambda r - 1/4)
      have ht : 1/4 + t^2 = lambda r := by
        dsimp [t]
        rw [Real.sq_sqrt (sub_nonneg.mpr hl)]
        ring
      have h := actual_normalized_cusp_frameFourier_eq_unique_imaginaryK
        z (NeZero.pos z) (originalFrame one) (U r) (hU r)
        (tau := t) (hu r one) (hp r one)
        (fun p h => by rw [ht]; exact hPDE r one p h) hm
      simpa only [maassOrderAt, if_pos hl, t] using h.exists
    · let nu : ℝ := Real.sqrt (1/4 - lambda r)
      have hnu : 0 ≤ nu := Real.sqrt_nonneg _
      have he : 1/4 - (nu : ℂ)^2 = (lambda r : ℂ) := by
        have hre : 1/4 - nu^2 = lambda r := by
          dsimp [nu]
          rw [Real.sq_sqrt (sub_nonneg.mpr (le_of_not_ge hl))]
          ring
        have hc := congrArg (fun x : ℝ => (x : ℂ)) hre
        push_cast at hc
        exact hc
      refine ⟨realMaassKCoefficient (chartPullback
        (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one))) m nu / 2, ?_⟩
      intro y hy
      simpa only [maassOrderAt, if_neg hl, nu] using
        actual_normalized_cusp_frameFourier_eq_realK
          z (NeZero.pos z) (originalFrame one) (U r) (hU r)
          (hu r one) (hp r one) hnu
          (fun p h => by rw [he]; exact hPDE r one p h) hm y hy
  refine ⟨fun one r m => if hm : m ≠ 0 then Classical.choose (hrow r one m hm) else 0, ?_⟩
  intro r one m hm y hy
  simpa only [dif_pos hm] using Classical.choose_spec (hrow r one m hm) y hy

end
end ImbalancedChen.Part3.M001
