import ImbalancedChen.Part3ActualCharacterAutomorphicContinuation
import ImbalancedChen.Part3Gamma0QuotientCellPushforward

/-! The existing Young Cramer and finite character formulas descend
to the actual spatial level quotient at every real spectral parameter. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110

noncomputable section
open UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
open ActualYoungDilationInverse20261110 ActualCriticalCuspEvaluation20261110
open ActualOrdinaryContinuousModes20261110 Gamma0DegeneracyMapSourceOnly

theorem criticalD_invariant {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hL : 0 < L) (j : Div L) (N : ℕ) (hN : 0 < N)
    (hle : q^2 * L ∣ N) (t : ℝ) (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N)
    (z : ℍ) :
    criticalD χ hL j (criticalPoint t) (g • z) = criticalD χ hL j (criticalPoint t) z := by
  have hV : (fun b : Div L => ordinary χ (criticalPoint t)
        (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • (g • z))) =
      (fun b : Div L => ordinary χ (criticalPoint t)
        (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)) := by
    funext b
    exact incoming_invariant χ hχ N hN (dilation hL b)
      ((level_at_dilation b).trans hle) t g hg z
  unfold criticalD
  rw [hV]

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalCusps20261110

noncomputable section
open UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
open ActualYoungDilationInverse20261110 ActualCriticalCuspEvaluation20261110
open ActualYoungCriticalD20261110 ActualCuspDenominatorClasses20261110
open private slot from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private Slot.pos Slot.j Slot.level from ImbalancedChen.Part3ActualNativeSpatialContinuity

theorem continuedDAt_invariant {N q : ℕ} [NeZero q] [NeZero N] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (f : Div N) (hd : q ∣ band N f.1) (t : ℝ)
    (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    continuedDAt χ f hd (criticalPoint t) (g • z) =
      continuedDAt χ f hd (criticalPoint t) z := by
  let S := slot (NeZero.pos q) f hd
  exact criticalD_invariant χ hχ (Slot.pos S) (Slot.j S) N (NeZero.pos N)
    (dvd_of_eq (Slot.level S)) t g hg z

end
end ImbalancedChen.Part3.ActualYoungCriticalCusps20261110

namespace ImbalancedChen.Part3.ActualContinuousClassFourier20261110

noncomputable section
open UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
open ActualYoungFormalClass20261110 ActualYoungCriticalCusps20261110
open ActualCriticalCuspEvaluation20261110 ActualCuspDenominatorClasses20261110
open private band_pos from ImbalancedChen.Part3ActualNativeSpatialContinuity

theorem channel_invariant {N : ℕ} [NeZero N] (i : CharacterSlots N) (t : ℝ) (g : SL(2,ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    channelFunction i.1 i.2 (criticalPoint t) (g • z) = channelFunction i.1 i.2 (criticalPoint t) z := by
  let : NeZero (band N i.1.1) := ⟨(band_pos i.1).ne'⟩
  let : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
  exact continuedDAt_invariant i.2.primitiveCharacter i.2.primitiveCharacter_isPrimitive
    i.1 i.2.conductor_dvd_level t g hg z

end
end ImbalancedChen.Part3.ActualContinuousClassFourier20261110

namespace ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110

noncomputable section
open UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualYoungDilationInverse20261110 ActualYoungCriticalCusps20261110
open ActualYoungFormalClass20261110 ActualCriticalCuspEvaluation20261110
open ActualCuspDenominatorClasses20261110 ActualContinuousClassFourier20261110
open Gamma0QuotientCellPushforward20261025a
open private band_pos from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private fromBand from ImbalancedChen.Part3ActualNativeSpatialContinuity

theorem native_invariant {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) (g : SL(2,ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    physicalFamily N t a (g • z) = physicalFamily N t a z := by
  classical
  rcases a with ⟨f, u⟩
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  have hξ (ξ : DirichletCharacter ℂ (band N f.1)) :
      fromBand f ξ (criticalPoint t) (g • z) = fromBand f ξ (criticalPoint t) z :=
    channel_invariant (⟨f, ξ⟩ : CharacterSlots N) t g hg z
  unfold physicalFamily parameterFamily
  simp only [hξ]

/-- The descended function on the given level quotient uses the
actual invariant ordinary cusp series at this t, including t=0. -/
def quotientProfile {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) : Gamma0OrbitSpace N → ℂ :=
  Quotient.lift (physicalFamily N t a) (by
    intro z w h
    obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp h
    rw [← hγ]
    exact native_invariant a t γ.val γ.property w)

@[simp] theorem quotientProfile_projection {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) (z : ℍ) :
    quotientProfile a t (orbitProjection N z) = physicalFamily N t a z := rfl

theorem quotientProfile_continuous {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) :
    Continuous (quotientProfile a t) := by
  unfold quotientProfile
  exact (native_spatial a t).quotient_lift _

theorem quotientProfile_measurable {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) :
    Measurable (quotientProfile a t) :=
  measurable_from_quotient.mpr (native_spatial a t).measurable

end
end ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
