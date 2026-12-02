import ImbalancedChen.Part3ActualParabolicFrameReindex
import ImbalancedChen.Part3Gamma0EffectiveActionKernel
import ImbalancedChen.Part3ActualNativeCuspRowClasses

/-! Isolation and class evaluation of the two actual signed primitive rows
at zero lower-left entry in the observing frame. -/
namespace ImbalancedChen.Part3.CharacterMiddleZeroFirstPairs20261026b

open EisensteinSeries PrimitiveEisensteinParameterAnalytic

def zeroFirstPlus : PrimitivePair :=
  ⟨![0, 1], by rw [EisensteinSeries.gammaSet_one_mem_iff]; simp⟩

def zeroFirstMinus : PrimitivePair :=
  ⟨![0, -1], by rw [EisensteinSeries.gammaSet_one_mem_iff]; simp⟩

/-- Actual gcd primitivity isolates the two oriented rows. -/
theorem primitive_zero_first_iff (w : PrimitivePair) :
    w.1 0 = 0 ↔ w = zeroFirstPlus ∨ w = zeroFirstMinus := by
  constructor
  · intro h0
    have hcop := (EisensteinSeries.mem_gammaSet_one w.1).mp w.property
    have h1 : w.1 1 = 1 ∨ w.1 1 = -1 := by
      simpa only [h0, isCoprime_zero_left, Int.isUnit_iff] using hcop
    rcases h1 with h1 | h1
    · left
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [zeroFirstPlus, h0, h1]
    · right
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [zeroFirstMinus, h0, h1]
  · rintro (rfl | rfl) <;> rfl

end ImbalancedChen.Part3.CharacterMiddleZeroFirstPairs20261026b

namespace ImbalancedChen.Part3.ActualParabolicIncoming20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup EisensteinSeries
open scoped MatrixGroups
open PrimitiveRealEisensteinAutomorphy CharacterEisensteinSeries
open CharacterMiddleZeroFirstPairs20261026b
open Gamma0EffectiveActionKernel20261024z Gamma0ParabolicBottomRow20261025a
open NativeAllCuspEisenstein20261026b ActualCharacterCuspExpansion20261110

local instance (N : ℕ) : DecidableEq (CuspRowClass N) := Classical.decEq _

private theorem inverse_row_plus (h : SL(2,ℤ)) :
    (primitivePairEquiv h).symm zeroFirstPlus = matrixRow h⁻¹ := by
  apply (primitivePairEquiv h).injective
  rw [Equiv.apply_symm_apply,← matrixRow_mul,inv_mul_cancel]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [matrixRow,bottomRow,zeroFirstPlus]

private theorem inverse_row_minus (h : SL(2,ℤ)) :
    (primitivePairEquiv h).symm zeroFirstMinus = matrixRow (-h⁻¹) := by
  apply (primitivePairEquiv h).injective
  rw [Equiv.apply_symm_apply,← matrixRow_mul,neg_mul,inv_mul_cancel]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [matrixRow,bottomRow,zeroFirstMinus]

theorem class_zero_rows (N : ℕ) (g h : SL(2,ℤ)) :
    let A := rowClass N (matrixRow g⁻¹)
    let B := rowClass N (matrixRow h⁻¹)
    inClass N g h zeroFirstPlus = (if B = A then 1 else 0) ∧
      inClass N g h zeroFirstMinus = (if B = A then 1 else 0) := by
  classical
  have hneg : rowClass N (matrixRow (-h⁻¹)) = rowClass N (matrixRow h⁻¹) := by
    apply Eq.symm
    apply Quotient.sound
    refine ⟨gamma0NegOne N,?_⟩
    change primitivePairEquiv (-1 : SL(2,ℤ)) (matrixRow h⁻¹) = _
    rw [← matrixRow_mul,mul_neg,mul_one]
  simp only [inClass,inverse_row_plus,inverse_row_minus,allowed_iff_same_class,hneg,and_self]

end
end ImbalancedChen.Part3.ActualParabolicIncoming20261110
