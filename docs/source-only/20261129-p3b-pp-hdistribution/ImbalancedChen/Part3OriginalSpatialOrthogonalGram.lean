import ImbalancedChen.Part3ActualContinuousPhysicalComplement
import ImbalancedChen.Part3ActualContinuousResolution

/-! The actual constant, all-frame cuspidal and continuous orthogonal
components in the original quotient Hilbert space. -/
namespace ImbalancedChen.Part3.OriginalProjectedContinuousCovariance20261112

noncomputable section
open Complex
open scoped BigOperators
open ActualContinuousPhysicalComplement20261112 ActualContinuousResolution20261112
open ActualMarkedContinuousCoordinates20261112 ActualContinuousGeneratorColumns20261112
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110

local instance cuspComplete (N : ℕ) [NeZero N] : CompleteSpace (allFrameCuspSubspace N (NeZero.pos N)) :=
  (allFrameCuspSubspace_closed N _).completeSpace_coe

/-- The three spatial components of the actual quotient Hilbert vector. -/
theorem physical_split (N : ℕ) [NeZero N] (v : QuotientL2 N) :
    v=(ℂ ∙ constantL2 N).starProjection v+(allFrameCuspSubspace N (NeZero.pos N)).starProjection v+
      (centeredSpace N).starProjection v := by
  let C := ℂ ∙ constantL2 N
  let D := allFrameCuspSubspace N (NeZero.pos N)
  let e := C.starProjection v
  let d := D.starProjection v
  let r := v-e-d
  have he : e ∈ C := C.starProjection_apply_mem v
  have hd : d ∈ D := D.starProjection_apply_mem v
  have hC : C ≤ Dᗮ := fun c hc w hw => inner_eq_zero_symm.mp ((cusp_le_constant_perp N hw) c hc)
  have hr : r ∈ centeredSpace N := by
    rw [centered_eq_physical_complement]
    refine ⟨Cᗮ.sub_mem (C.sub_starProjection_mem_orthogonal v) (cusp_le_constant_perp N hd),?_⟩
    have E : r=v-d-e := by dsimp [r]; abel
    rw [E]
    exact Dᗮ.sub_mem (D.sub_starProjection_mem_orthogonal v) (hC he)
  have hz : v-r ∈ (centeredSpace N)ᗮ := by
    intro w hw
    rw [centered_eq_physical_complement] at hw
    have E : v-r=e+d := by dsimp [r]; abel
    rw [E,inner_add_right,inner_eq_zero_symm.mp (hw.1 e he),inner_eq_zero_symm.mp (hw.2 d hd),add_zero]
  have P := (centeredSpace N).eq_starProjection_of_mem_orthogonal hr hz
  change v=e+d+(centeredSpace N).starProjection v
  rw [P]
  dsimp only [r]
  abel

private theorem projected_inner {N : ℕ} [NeZero N] (K : Submodule ℂ (QuotientL2 N))
    [K.HasOrthogonalProjection] (v w : QuotientL2 N) :
    inner ℂ v (K.starProjection w)=inner ℂ (K.starProjection v) (K.starProjection w) := by
  have H := K.starProjection_inner_eq_zero v (K.starProjection w) (K.starProjection_apply_mem w)
  rwa [inner_sub_left,sub_eq_zero] at H

theorem spatial_orthogonal_gram (N : ℕ) [NeZero N] (v w : QuotientL2 N) :
    let C := ℂ ∙ constantL2 N
    let D := allFrameCuspSubspace N (NeZero.pos N)
    inner ℂ v w = inner ℂ (C.starProjection v) (C.starProjection w)+
      inner ℂ (D.starProjection v) (D.starProjection w)+
      (1/2 : ℂ)*∑ a : Parameters N,inner ℂ (analysis N a v) (analysis N a w) := by
  dsimp only
  calc
    _ = inner ℂ v ((ℂ ∙ constantL2 N).starProjection w+(allFrameCuspSubspace N (NeZero.pos N)).starProjection w+
        (centeredSpace N).starProjection w) := congrArg (inner ℂ v) (physical_split N w)
    _ = _ := by
      rw [inner_add_right,inner_add_right,projected_inner (ℂ ∙ constantL2 N),
        projected_inner (allFrameCuspSubspace N (NeZero.pos N)),projected_inner (centeredSpace N),
        continuous_projection_gram]

end
end ImbalancedChen.Part3.OriginalProjectedContinuousCovariance20261112
