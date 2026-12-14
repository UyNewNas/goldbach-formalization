import V4MaassNativePDE
import V4MaassDescend
import ImbalancedChen.Part3ActualQuotientMaassPeriod

/-! F041.M.pde: the existing Fourier-row consumer, with its original U
and lambda, receives the two normalized-frame premises from native data.
The native classical spectral representative is not constructed here. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- Literal P24/P25 family binders. The same lemma also specializes to
P55/P56 with the original oldspace representative and eigenvalue family. -/
theorem v4_native_maass_family_frames
    {JMaass : ℕ+ → Type}
    (eigenvalue : ∀ z, JMaass z → ℝ)
    (U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ)
    (hNative : ∀ z r, ContDiffOn ℝ 2
      (chartPullback (U z r ∘ orbitProjection z.val)) upperDomain)
    (hNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U z r ∘ orbitProjection z.val))) p +
         partialY (partialY (chartPullback (U z r ∘ orbitProjection z.val))) p) =
        (eigenvalue z r : ℂ) * chartPullback (U z r ∘ orbitProjection z.val) p) :
    (∀ z r one, ContDiffOn ℝ 2
      (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
        (NeZero.pos z.val) (originalFrame one))) upperDomain) ∧
    (∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p +
         partialY (partialY (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p) =
        (eigenvalue z r : ℂ) * chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)) p) := by
  have h (z : ℕ+) (r : JMaass z) (one : Bool) :=
    v4_actual_normalized_chart_maass z.val (NeZero.pos z.val) (originalFrame one)
      (U z r) (eigenvalue z r : ℂ) (hNative z r) (hNativePDE z r)
  exact ⟨fun z r one => (h z r one).1, fun z r one => (h z r one).2⟩

/-- Use the original consumer: no independent frame PDE, periodicity, or
Fourier-row premise. Native C2, native PDE and L2 remain explicit inputs. -/
theorem v4_actual_maass_fourier_rows_of_native
    {ι : Type*} (z : ℕ) [NeZero z]
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (hu : ∀ r, ContDiffOn ℝ 2
      (chartPullback (U r ∘ orbitProjection z)) upperDomain)
    (hPDE : ∀ r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U r ∘ orbitProjection z))) p +
         partialY (partialY (chartPullback (U r ∘ orbitProjection z))) p) =
        (lambda r : ℂ) * chartPullback (U r ∘ orbitProjection z) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
      ∀ r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one) (U r) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R one r m := by
  have h (r : ι) (one : Bool) :=
    v4_actual_normalized_chart_maass z (NeZero.pos z) (originalFrame one)
      (U r) (lambda r : ℂ) (hu r) (hPDE r)
  exact actual_maass_basis_fourier_rows_of_quotient z lambda U hU
    (fun r one => (h r one).1) (fun r one => (h r one).2)

/-- Connect the original classical invariant representatives directly to
P24/P25, using the already checked quotient descent. The classical native
C2/PDE input is retained verbatim on the upper-half-plane function. -/
theorem v4_descended_native_maass_family_frames
    {JMaass : ℕ+ → Type}
    (eigenvalue : ∀ z, JMaass z → ℝ)
    (φ : ∀ z : ℕ+, JMaass z → ℍ → ℂ)
    (hφ : ∀ z r (γ : CongruenceSubgroup.Gamma0 z.val) (w : ℍ),
      φ z r (γ • w) = φ z r w)
    (hNative : ∀ z r, ContDiffOn ℝ 2 (chartPullback (φ z r)) upperDomain)
    (hNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (φ z r))) p +
         partialY (partialY (chartPullback (φ z r))) p) =
        (eigenvalue z r : ℂ) * chartPullback (φ z r) p) :
    let U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ :=
      fun z r => v4MaassDescend z.val (φ z r) (hφ z r)
    (∀ z r one, ContDiffOn ℝ 2
      (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
        (NeZero.pos z.val) (originalFrame one))) upperDomain) ∧
    (∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p +
         partialY (partialY (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p) =
        (eigenvalue z r : ℂ) * chartPullback (U z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)) p) := by
  let U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ :=
    fun z r => v4MaassDescend z.val (φ z r) (hφ z r)
  have heq (z : ℕ+) (r : JMaass z) : U z r ∘ orbitProjection z.val = φ z r := by
    funext w
    exact v4MaassDescend_projection z.val (φ z r) (hφ z r) w
  exact v4_native_maass_family_frames eigenvalue U
    (fun z r => by rw [heq z r]; exact hNative z r)
    (fun z r p hp => by rw [heq z r]; exact hNativePDE z r p hp)

#print axioms v4_descended_native_maass_family_frames
#print axioms v4_native_maass_family_frames
#print axioms v4_actual_maass_fourier_rows_of_native
end
end ImbalancedChen.Part3.M001
