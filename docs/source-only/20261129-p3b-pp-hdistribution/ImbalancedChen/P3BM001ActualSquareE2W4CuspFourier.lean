import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp
import ImbalancedChen.Part3ActualCuspFourierSection

/-! The exact signed phase of the measured cusp-one Fourier coefficient. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open ActualCuspFourierSectionSourceOnly
open P3CuspTranslationFourierPhaseSourceOnly (cuspShift)
open P3Period64NativeReconstructionSourceOnly (e_add)

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem fourier_cuspShift_int (z : ℕ) (h : ℤ) :
    (_root_.fourier h (cuspShift z) : ℂ) = phase ((h : ℝ) / (z : ℝ)) := by
  rw [cuspShift, _root_.fourier_coe_apply]
  simp only [P3Period64NativeReconstructionSourceOnly.e]
  congr 1
  push_cast
  ring

/-- The inverse phase in the actual B15 geometric row cancels the chart
translation of the normalized-Haar coefficient at its same signed index. -/
theorem f041SignedCuspPhase_mul_actualOldFourierCoeff
    (a : MediumAtom) (q : F041BetaKey) (negativeM : Bool) (hz : 0 < q.2)
    (f : ℍ → ℂ) (hfΓ : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 q.2 →
      ∀ w : ℍ, f (γ • w) = f w) (y : ℝ) (hy : 0 < y) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    phase (-(h : ℝ) / (q.2 : ℝ)) * oldFourierCoeff q.2 hz f hfΓ y hy h =
      newFourierCoeff q.2 hz f hfΓ y hy h := by
  intro h
  rw [oldFourierCoeff_phase, fourier_cuspShift_int, ← mul_assoc, ← e_add,
    neg_div, neg_add_cancel]
  simp [P3Period64NativeReconstructionSourceOnly.e]

end
end ImbalancedChen.Part3.M001
