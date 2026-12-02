import ImbalancedChen.Part3ActualYoungCramerExpansion
import Batteries.Tactic.OpenPrivate

/-! The original physical character slot uses the exact canonical Young
conductor and Cramer coefficients at its given cusp. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators
open ActualYoungDilationInverse20261110 ActualYoungCriticalD20261110 ActualYoungCriticalCusps20261110
open ActualCuspDenominatorClasses20261110 ActualYoungFormalClass20261110
open private slot Slot.L Slot.pos Slot.j Slot.level Slot.denominator from ImbalancedChen.Part3ActualNativeSpatialContinuity

local instance bandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩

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
  exact ⟨Slot.L S,Slot.pos S,Slot.j S,Slot.level S,Slot.denominator S,fun _ _ => rfl⟩

end
end ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

namespace ImbalancedChen.Part3.ActualContinuousClassFourier20261110

noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators
open ActualYoungDilationInverse20261110 ActualYoungCriticalD20261110 ActualYoungCriticalProjection20261110
open ActualCriticalCuspEvaluation20261110 ActualCuspDenominatorClasses20261110 ActualYoungFormalClass20261110
open ActualOrdinaryContinuousModes20261110

local instance bandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩
local instance conductorNe {N : ℕ} [NeZero N] (i : CharacterSlots N) : NeZero i.2.conductor :=
  ⟨i.2.conductor_ne_zero⟩

structure Slot {N : ℕ} [NeZero N] (i : CharacterSlots N) where
  L : ℕ
  pos : 0 < L
  j : Div L
  level : i.2.conductor^2*L = N
  denominator : i.2.conductor*j.1 = i.1.1
  realized : ∀ s z, channelFunction i.1 i.2 s z = criticalD i.2.primitiveCharacter pos j s z

def originalSlot {N : ℕ} [NeZero N] (i : CharacterSlots N) : Slot i := Classical.choice (by
  obtain ⟨L,hL,j,hN,hf,he⟩ := channel_slot i.1 i.2
  exact ⟨⟨L,hL,j,hN,hf,he⟩⟩)

theorem legal {N : ℕ} [NeZero N] {i : CharacterSlots N} (S : Slot i) (b : Div S.L) :
    i.2.conductor^2*(dilation S.pos b : ℕ) ∣ N := by
  change i.2.conductor^2*b.1 ∣ N
  exact (level_at_dilation (q := i.2.conductor) b).trans (dvd_of_eq S.level)

theorem original_expansion {N : ℕ} [NeZero N] (i : CharacterSlots N) (t : ℝ) :
    channelFunction i.1 i.2 (criticalPoint t) =
      fun z => ∑ b : Div (originalSlot i).L,
        dilationCoefficient i.2.primitiveCharacter (criticalPoint t) (originalSlot i).j b *
          incoming i.2.primitiveCharacter (dilation (originalSlot i).pos b) t z := by
  funext z
  rw [(originalSlot i).realized,D_as_dilations]
  rfl

end
end ImbalancedChen.Part3.ActualContinuousClassFourier20261110
