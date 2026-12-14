import V4MaassConformalChain
import V4MaassMobiusFactor

/-! F041.M.pde: instantiate the verified conformal covariance on the
actual normalized cusp matrix, keeping the original level and frame. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Matrix Matrix.SpecialLinearGroup Complex UpperHalfPlane Set
open scoped MatrixGroups UpperHalfPlane Laplacian
open Gamma0GeneralCuspUnitPeriod20261025a

def v4UpperDomainC : Set ℂ := {z | 0 < z.im}

theorem v4UpperDomainC_isOpen : IsOpen v4UpperDomainC :=
  isOpen_lt continuous_const Complex.continuous_im

def v4NormalizedMobius (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ)) (z : ℂ) : ℂ :=
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN gamma)
  UpperHalfPlane.num A z / UpperHalfPlane.denom A z

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized matrix acts by this very complex map. -/
theorem v4_normalizedMobius_coe
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ)) (z : ℍ) :
    v4NormalizedMobius N hN gamma z = ((normalizedScaling N hN gamma • z : ℍ) : ℂ) := by
  symm
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

theorem v4_normalizedMobius_mapsTo
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ)) :
    MapsTo (v4NormalizedMobius N hN gamma) v4UpperDomainC v4UpperDomainC := by
  intro z hz
  let u : ℍ := ⟨z, hz⟩
  change 0 < (v4NormalizedMobius N hN gamma (u : ℂ)).im
  rw [v4_normalizedMobius_coe]
  exact (normalizedScaling N hN gamma • u).im_pos

set_option backward.isDefEq.respectTransparency false in
theorem v4_normalizedMobius_contDiffOn
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ)) :
    ContDiffOn ℂ 2 (v4NormalizedMobius N hN gamma) v4UpperDomainC := by
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN gamma)
  have hn : ContDiffOn ℂ 2 (UpperHalfPlane.num A) v4UpperDomainC := by
    change ContDiffOn ℂ 2 (fun w : ℂ => (A 0 0 : ℂ) * w + (A 0 1 : ℂ)) _
    fun_prop
  have hd : ContDiffOn ℂ 2 (UpperHalfPlane.denom A) v4UpperDomainC := by
    change ContDiffOn ℂ 2 (fun w : ℂ => (A 1 0 : ℂ) * w + (A 1 1 : ℂ)) _
    fun_prop
  have hd0 : ∀ w ∈ v4UpperDomainC, UpperHalfPlane.denom A w ≠ 0 := by
    intro w hw
    exact UpperHalfPlane.denom_ne_zero_of_im A (ne_of_gt (show 0 < w.im from hw))
  exact hn.div hd hd0

theorem v4_normalizedMobius_height
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ)) (z : ℂ) (hz : z ∈ v4UpperDomainC) :
    (v4NormalizedMobius N hN gamma z).im =
      z.im * ‖deriv (v4NormalizedMobius N hN gamma) z‖ := by
  let u : ℍ := ⟨z, hz⟩
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN gamma)
  have hd : deriv (v4NormalizedMobius N hN gamma) z =
      1 / (UpperHalfPlane.denom A z)^2 :=
    (v4_normalizedScaling_mobius_deriv N hN gamma u).deriv
  rw [hd]
  have he := v4_normalizedMobius_coe N hN gamma u
  change v4NormalizedMobius N hN gamma z =
    ((normalizedScaling N hN gamma • u : ℍ) : ℂ) at he
  rw [he]
  exact v4_normalizedScaling_height_deriv_norm N hN gamma u

/-- Derive both regularity and the same eigenvalue equation on the actual
normalized frame from the native upper-plane equation. -/
theorem v4_normalizedScaling_maass_transfer
    (N : ℕ) (hN : 0 < N) (gamma : SL(2, ℤ))
    {f : ℂ → ℂ} {lambda : ℂ}
    (hf : ContDiffOn ℝ 2 f v4UpperDomainC)
    (hPDE : ∀ w ∈ v4UpperDomainC, -((w.im : ℂ)^2) * Δ f w = lambda * f w) :
    ContDiffOn ℝ 2 (f ∘ v4NormalizedMobius N hN gamma) v4UpperDomainC ∧
      ∀ z ∈ v4UpperDomainC,
        -((z.im : ℂ)^2) * Δ (f ∘ v4NormalizedMobius N hN gamma) z =
          lambda * (f ∘ v4NormalizedMobius N hN gamma) z := by
  have hg := v4_normalizedMobius_contDiffOn N hN gamma
  have hm := v4_normalizedMobius_mapsTo N hN gamma
  refine ⟨hf.comp (hg.restrict_scalars ℝ) hm, ?_⟩
  intro z hz
  exact v4_hyperbolic_laplacian_comp_analytic
    v4UpperDomainC_isOpen v4UpperDomainC_isOpen hz hm hf hg
    (v4_normalizedMobius_height N hN gamma z hz) hPDE

#print axioms v4_normalizedMobius_coe
#print axioms v4_normalizedMobius_contDiffOn
#print axioms v4_normalizedMobius_height
#print axioms v4_normalizedScaling_maass_transfer
end
end ImbalancedChen.Part3.M001
