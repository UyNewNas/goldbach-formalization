import V4MaassNativeConsumer

/-! F041.M.pde / M.section: consume the original classical representative
directly, with reduced-carrier L2 on that very representative. No independent
quotient L2 premise, normalized-frame PDE premise or replacement family. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open Gamma0QuotientCellPushforward20261025a
open Gamma0ActualConstantMode20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- The original reduced-carrier L2 condition and the native PDE on the same
Gamma0-invariant representative give the original Fourier rows of its descent. -/
theorem v4_actual_maass_fourier_rows_of_classical_native
    {ι : Type*} (z : ℕ) [NeZero z]
    (lambda : ι → ℝ) (φ : ι → ℍ → ℂ)
    (hφ : ∀ r (γ : CongruenceSubgroup.Gamma0 z) (w : ℍ),
      φ r (γ • w) = φ r w)
    (hL2 : ∀ r, MemLp (fun w : reducedCarrier z => φ r w) 2
      (reducedCarrierMeasure z))
    (hNative : ∀ r, ContDiffOn ℝ 2 (chartPullback (φ r)) upperDomain)
    (hNativePDE : ∀ r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (φ r))) p +
         partialY (partialY (chartPullback (φ r))) p) =
        (lambda r : ℂ) * chartPullback (φ r) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
      ∀ r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one)
          (v4MaassDescend z (φ r) (hφ r)) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R one r m := by
  let U : ι → Gamma0OrbitSpace z → ℂ :=
    fun r => v4MaassDescend z (φ r) (hφ r)
  have heq (r : ι) : U r ∘ orbitProjection z = φ r := by
    funext w
    exact v4MaassDescend_projection z (φ r) (hφ r) w
  have hU (r : ι) : MemLp (U r) 2 (carrierPushforward z) :=
    v4MaassDescend_memLp z (φ r) (hφ r) (hL2 r)
  exact v4_actual_maass_fourier_rows_of_native z lambda U hU
    (fun r => by rw [heq r]; exact hNative r)
    (fun r p hp => by rw [heq r]; exact hNativePDE r p hp)

#print axioms v4_actual_maass_fourier_rows_of_classical_native
end
end ImbalancedChen.Part3.M001
