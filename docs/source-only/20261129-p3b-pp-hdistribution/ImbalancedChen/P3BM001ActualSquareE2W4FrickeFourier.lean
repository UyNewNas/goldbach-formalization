import ImbalancedChen.P3BM001ActualSquareE2W4CuspFourier
import ImbalancedChen.Part3ActualFrickeCuspPhase

/-! The signed B15 cusp-one Fourier mark in the actual Fricke chart. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open ActualCuspFourierSectionSourceOnly
open ActualFrickeCuspPhase20261025a

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The inverse B15 cusp phase transports the normalized-Haar Fourier
coefficient in the original cusp-one chart to the literal Fricke chart. -/
theorem f041SignedCuspPhase_mul_sigmaOneFourierCoeff_eq_fricke
    (a : MediumAtom) (q : F041BetaKey) (negativeM : Bool) (hz : 0 < q.2)
    (f : ℍ → ℂ) (hfΓ : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 q.2 →
      ∀ w : ℍ, f (γ • w) = f w) (y : ℝ) (hy : 0 < y) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    phase (-(h : ℝ) / (q.2 : ℝ)) *
        _root_.fourierCoeff (sigmaOneSection q.2 hz f hfΓ y hy) h =
      frickeFourierCoeff q.2 hz f hfΓ y hy h := by
  simpa only [sigmaOneSection_eq_oldSection, frickeFourierCoeff, oldFourierCoeff,
    newFourierCoeff, newSection_eq_frickeSection] using
    f041SignedCuspPhase_mul_actualOldFourierCoeff a q negativeM hz f hfΓ y hy

end
end ImbalancedChen.Part3.M001
