import ImbalancedChen.Part3Gamma0QuotientConullTransport
import ImbalancedChen.Part3AllNormalizedCuspAnnihilator

/-! F041.M.descend / M.orth: descend the actual weight-zero
Gamma0-invariant representative, retaining its literal values and
the exact reduced fundamental-domain L2 vector. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped MatrixGroups UpperHalfPlane
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a

def v4MaassDescend (N : ℕ) (φ : ℍ → ℂ)
    (hφ : ∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ (γ • w) = φ w) : Gamma0OrbitSpace N → ℂ :=
  Quotient.lift φ (by
    intro z w h
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp h
    rw [← hγ]
    exact hφ γ w)

@[simp] theorem v4MaassDescend_projection (N : ℕ) (φ : ℍ → ℂ)
    (hφ : ∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ (γ • w) = φ w) (w : ℍ) :
    v4MaassDescend N φ hφ (orbitProjection N w) = φ w := rfl

theorem v4MaassDescend_memLp (N : ℕ) [NeZero N] (φ : ℍ → ℂ)
    (hφ : ∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ (γ • w) = φ w)
    (hL2 : MemLp (fun w : reducedCarrier N => φ w) 2
      (reducedCarrierMeasure N)) :
    MemLp (v4MaassDescend N φ hφ) 2 (carrierPushforward N) := by
  rw [← reducedProjection_map_measure N]
  apply (reducedProjection_measurableEmbedding N).memLp_map_measure_iff.mpr
  exact hL2

theorem v4MaassDescend_toCarrier (N : ℕ) [NeZero N] (φ : ℍ → ℂ)
    (hφ : ∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ (γ • w) = φ w)
    (hL2 : MemLp (fun w : reducedCarrier N => φ w) 2
      (reducedCarrierMeasure N)) :
    quotientL2ToReducedCarrier N
      ((v4MaassDescend_memLp N φ hφ hL2).toLp (v4MaassDescend N φ hφ)) =
        hL2.toLp (fun w : reducedCarrier N => φ w) := by
  let U := v4MaassDescend N φ hφ
  let hU := v4MaassDescend_memLp N φ hφ hL2
  apply Lp.ext
  have hcomp := Lp.coeFn_compMeasurePreserving (hU.toLp U)
    (reducedProjection_measurePreserving N)
  have hrep := (reducedProjection_measurePreserving N).quasiMeasurePreserving.ae_eq_comp
    hU.coeFn_toLp
  filter_upwards [hcomp, hrep, hL2.coeFn_toLp] with w hw hu hv
  change (Lp.compMeasurePreserving (reducedProjection N)
    (reducedProjection_measurePreserving N) (hU.toLp U)) w = _
  rw [hw]
  change (hU.toLp U) (reducedProjection N w) = _
  rw [show (hU.toLp U) (reducedProjection N w) = U (reducedProjection N w) from hu, hv]
  rfl

theorem v4MaassDescend_orthonormal {ι : Type*} (N : ℕ) [NeZero N]
    (φ : ι → ℍ → ℂ)
    (hφ : ∀ r (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ r (γ • w) = φ r w)
    (hL2 : ∀ r, MemLp (fun w : reducedCarrier N => φ r w) 2
      (reducedCarrierMeasure N))
    (hOrth : Orthonormal ℂ (fun r => (hL2 r).toLp
      (fun w : reducedCarrier N => φ r w))) :
    Orthonormal ℂ (fun r => (v4MaassDescend_memLp N (φ r) (hφ r) (hL2 r)).toLp
      (v4MaassDescend N (φ r) (hφ r))) := by
  apply (quotientL2ToReducedCarrier N).orthonormal_comp_iff.mp
  have h : (quotientL2ToReducedCarrier N) ∘
      (fun r => (v4MaassDescend_memLp N (φ r) (hφ r) (hL2 r)).toLp
        (v4MaassDescend N (φ r) (hφ r))) =
        fun r => (hL2 r).toLp (fun w : reducedCarrier N => φ r w) :=
    funext (fun r => v4MaassDescend_toCarrier N (φ r) (hφ r) (hL2 r))
  rw [h]
  exact hOrth

#print axioms v4MaassDescend_projection
#print axioms v4MaassDescend_memLp
#print axioms v4MaassDescend_toCarrier
#print axioms v4MaassDescend_orthonormal
end
end ImbalancedChen.Part3.M001
