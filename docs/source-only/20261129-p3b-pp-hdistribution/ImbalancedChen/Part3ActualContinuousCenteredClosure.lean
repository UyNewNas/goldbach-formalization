import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The original T04 closed span of the original centered zero-mode
Poincaré generators in their actual quotient Hilbert space. -/

namespace ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112

noncomputable section
open Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b AllNormalizedCuspAnnihilator20261026b

def removeConstant (N : ℕ) [NeZero N] : QuotientL2 N →L[ℂ] QuotientL2 N :=
  ContinuousLinearMap.id ℂ _ - (ℂ ∙ constantL2 N).starProjection

def centeredSeed (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (ψ : SmoothHeightSeed) : QuotientL2 N :=
  removeConstant N (frameZeroSeedL2 N (NeZero.pos N) g ψ.toHeightSeed)

theorem centered_inner (N : ℕ) [NeZero N] (V W : QuotientL2 N) :
    inner ℂ (removeConstant N V) (removeConstant N W) =
      inner ℂ V W-inner ℂ V ((ℂ ∙ constantL2 N).starProjection W) := by
  let C := ℂ ∙ constantL2 N
  change inner ℂ (V-C.starProjection V) (W-C.starProjection W) = _
  have H := C.starProjection_inner_eq_zero W (C.starProjection V) (C.starProjection_apply_mem V)
  rw [inner_sub_left,inner_eq_zero_symm.mp H,sub_zero,inner_sub_right]

end
end ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112

namespace ImbalancedChen.Part3.ActualContinuousResolution20261112

noncomputable section
open Set Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups
open ActualHorocycleSynthesisBound20261112
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b

def generators (N : ℕ) [NeZero N] : Set (QuotientL2 N) :=
  {v | ∃ (g : SL(2,ℤ)) (ψ : SmoothHeightSeed),centeredSeed N g ψ = v}

def centeredSpace (N : ℕ) [NeZero N] : Submodule ℂ (QuotientL2 N) :=
  (Submodule.span ℂ (generators N)).topologicalClosure

theorem centered_closed (N : ℕ) [NeZero N] : IsClosed (centeredSpace N : Set (QuotientL2 N)) :=
  (Submodule.span ℂ (generators N)).isClosed_topologicalClosure

instance centeredComplete (N : ℕ) [NeZero N] : CompleteSpace (centeredSpace N) :=
  (centered_closed N).completeSpace_coe

theorem centeredSeed_mem (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (ψ : SmoothHeightSeed) :
    centeredSeed N g ψ ∈ centeredSpace N :=
  (Submodule.span ℂ (generators N)).le_topologicalClosure (Submodule.subset_span ⟨g,ψ,rfl⟩)

theorem centered_le (N : ℕ) [NeZero N] {K : Submodule ℂ (QuotientL2 N)} (hK : IsClosed (K : Set (QuotientL2 N)))
    (H : ∀ g ψ, centeredSeed N g ψ ∈ K) : centeredSpace N ≤ K :=
  (Submodule.span ℂ (generators N)).topologicalClosure_minimal (Submodule.span_le.mpr (by
    rintro _ ⟨g,ψ,rfl⟩
    exact H g ψ)) hK

theorem centered_perp_iff (N : ℕ) [NeZero N] (v : QuotientL2 N) :
    v ∈ (centeredSpace N)ᗮ ↔ ∀ g ψ, inner ℂ (centeredSeed N g ψ) v=0 := by
  refine ⟨fun hv g ψ => hv _ (centeredSeed_mem N g ψ),?_⟩
  intro H
  have J : centeredSpace N ≤ (ℂ ∙ v)ᗮ :=
    centered_le N (Submodule.isClosed_orthogonal _) (fun g ψ =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (H g ψ))
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (J hx)

end
end ImbalancedChen.Part3.ActualContinuousResolution20261112
