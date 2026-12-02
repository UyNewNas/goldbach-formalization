import ImbalancedChen.Part3ActualNativeSpatialContinuity

/-! The original denominator and primitive conductor of the actual channel. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane
open ActualYoungFormalClass20261110 ActualYoungCriticalD20261110
open ActualYoungDilationInverse20261110 ActualCuspDenominatorClasses20261110
open private band_pos from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private slot Slot.L Slot.pos Slot.j Slot.level Slot.denominator from
  ImbalancedChen.Part3ActualNativeSpatialContinuity

local instance bandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(band_pos f).ne'⟩

/-- Each occupied physical character channel carries its actual conductor,
level, original denominator and one fixed coefficient per admissible
dilation. These coefficients are independent of the observing cusp, z,
Fourier sign and Fourier index. -/
theorem channel_slot {N : ℕ} [NeZero N] (f : Div N) (ξ : DirichletCharacter ℂ (band N f.1)) :
    letI : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    ∃ (L : ℕ) (hL : 0 < L) (j : Div L), ξ.conductor^2*L = N ∧ ξ.conductor*j.1 = f.1 ∧
      ∀ s z, channelFunction f ξ s z = criticalD ξ.primitiveCharacter hL j s z := by
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  let S := slot (NeZero.pos ξ.conductor) f ξ.conductor_dvd_level
  exact ⟨Slot.L S, Slot.pos S, Slot.j S, Slot.level S, Slot.denominator S, fun _ _ => rfl⟩

end
end ImbalancedChen.Part3.ActualYoungCriticalProjection20261110
