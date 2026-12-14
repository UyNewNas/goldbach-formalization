import V4MaassNativeConsumer
import V4MaassComplete
import V4MaassZero

/-! F041.M: same-family application of the already checked local transfers.
P19/P20 are definitionally the descent of the selected classical family;
P21--P25 use that very family. The classical AE cusp completeness and
native eigenfunction inputs remain explicit. No new external theorem. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped MatrixGroups UpperHalfPlane Topology BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open AllNormalizedCuspAnnihilator20261026b
open Gamma0GeneralCuspUnitPeriod20261025a
open NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz ActualMaassFourierODE20261026a
open ActualContinuousPoincarePairing20261110
open ActualCompactBruhatKernel20261025a (horizontalPoint)

/-- Apply the existing descent, zero-mode, completeness and native PDE
suppliers to one classical family, keeping the P19--P25 literal binders.
The classical approximation premise is exactly the premise of M.complete,
not an assumption of completeness in the Lean annihilator. -/
set_option maxHeartbeats 1600000 in
theorem v4_maass_same_classical_family_inputs
    {JMaass : ℕ+ → Type}
    (eigenvalue : ∀ z, JMaass z → ℝ)
    (φ : ∀ z : ℕ+, JMaass z → ℍ → ℂ)
    (hφ : ∀ z r (γ : CongruenceSubgroup.Gamma0 z.val) (w : ℍ),
      φ z r (γ • w) = φ z r w)
    (hL2 : ∀ (z : ℕ+) (r : JMaass z), MemLp (fun w : reducedCarrier z.val => φ z r w) 2
      (reducedCarrierMeasure z.val))
    (hClassicalZero : ∀ z r (g : SL(2, ℤ)), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      (if hy : 0 < y then ∫ x in Ico (0 : ℝ) 1,
        φ z r (normalizedScaling z.val (NeZero.pos z.val) g • horizontalPoint y hy x)
      else 0) = 0)
    (hClassicalOrth : ∀ z, Orthonormal ℂ (fun r => (hL2 z r).toLp
      (fun w : reducedCarrier z.val => φ z r w)))
    (hApprox : ∀ (z : ℕ+) (f : ℍ → ℂ),
      Measurable f →
      (∀ (γ : CongruenceSubgroup.Gamma0 z.val) (w : ℍ), f (γ • w) = f w) →
      ∀ (hf : MemLp (fun w : reducedCarrier z.val => f w) 2 (reducedCarrierMeasure z.val)),
      (∀ g : SL(2, ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        (if hy : 0 < y then
          ∫ x in Ico (0 : ℝ) 1,
            f (normalizedScaling z.val (NeZero.pos z.val) g • horizontalPoint y hy x)
         else 0) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (s : Finset (JMaass z)) (a : JMaass z → ℂ),
        ‖hf.toLp (fun w : reducedCarrier z.val => f w) -
          ∑ j ∈ s, a j • (hL2 z j).toLp (fun w : reducedCarrier z.val => φ z j w)‖ < ε)
    (hNative : ∀ z r, ContDiffOn ℝ 2 (chartPullback (φ z r)) upperDomain)
    (hNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (φ z r))) p +
         partialY (partialY (chartPullback (φ z r))) p) =
        (eigenvalue z r : ℂ) * chartPullback (φ z r) p) :
    let U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ :=
      fun z r => v4MaassDescend z.val (φ z r) (hφ z r)
    let hU : ∀ z r, MemLp (U z r) 2 (carrierPushforward z.val) :=
      fun z r => v4MaassDescend_memLp z.val (φ z r) (hφ z r) (hL2 z r)
    (∀ z r (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier z.val (NeZero.pos z.val) g (U z r) 0 y = 0) ∧
    (∀ z, Orthonormal ℂ (fun r => (hU z r).toLp (U z r))) ∧
    (∀ z, allFrameCuspSubspace z.val (NeZero.pos z.val) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU z r).toLp (U z r)))).topologicalClosure) ∧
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
  intro U hU
  have heq (z : ℕ+) (r : JMaass z) : U z r ∘ orbitProjection z.val = φ z r := by
    funext w
    exact v4MaassDescend_projection z.val (φ z r) (hφ z r) w
  have hframes := v4_descended_native_maass_family_frames eigenvalue φ hφ hNative hNativePDE
  refine ⟨?_, ?_, ?_, hframes.1, hframes.2⟩
  · intro z r
    apply v4MaassDescend_zero_of_classical_ae z.val (φ z r) (hφ z r) ?_ (hClassicalZero z r)
    intro g
    exact (v4_actual_normalized_chart_contDiffOn z.val (NeZero.pos z.val) g (U z r)
      (by rw [heq z r]; exact hNative z r)).continuousOn
  · intro z
    exact v4MaassDescend_orthonormal z.val (φ z) (hφ z) (hL2 z) (hClassicalOrth z)
  · intro z
    exact v4MaassComplete_of_classical_ae_cusp_approx z.val (φ z) (hφ z) (hL2 z) (hApprox z)

/-- P55/P56: instantiate the checked P24/P25 transfer at the original
sigma-indexed dilation family, with eigenvalue obEll z r.1 unchanged. -/
theorem v4_native_oldspace_family_frames
    {OB : ℕ+ → Type} {OD : ∀ z, OB z → Type}
    (obEll : ∀ z, OB z → ℝ)
    (D : ∀ z : ℕ+, (Σ a, OD z a) → Gamma0OrbitSpace z.val → ℂ)
    (hNative : ∀ z r, ContDiffOn ℝ 2
      (chartPullback (D z r ∘ orbitProjection z.val)) upperDomain)
    (hNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (D z r ∘ orbitProjection z.val))) p +
         partialY (partialY (chartPullback (D z r ∘ orbitProjection z.val))) p) =
        (obEll z r.1 : ℂ) * chartPullback (D z r ∘ orbitProjection z.val) p) :
    (∀ z r one, ContDiffOn ℝ 2
      (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val
        (NeZero.pos z.val) (originalFrame one))) upperDomain) ∧
    (∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p +
         partialY (partialY (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)))) p) =
        (obEll z r.1 : ℂ) * chartPullback (D z r ∘ normalizedCuspQuotientMap z.val
          (NeZero.pos z.val) (originalFrame one)) p) :=
  v4_native_maass_family_frames (fun z r => obEll z r.1) D hNative hNativePDE

#print axioms v4_maass_same_classical_family_inputs
#print axioms v4_native_oldspace_family_frames
end
end ImbalancedChen.Part3.M001
