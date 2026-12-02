import ImbalancedChen.Part3Gamma0ParabolicCosetRows
import ImbalancedChen.Part3ActualInfinityKloostermanSeed

/-! The archived periodic Fourier-radial seed on the genuine parabolic quotient. -/

namespace ImbalancedChen.Part3.CompactParabolicNormalIndex20261025a
noncomputable section
open scoped UpperHalfPlane
open ImbalancedChen.Part3.Gamma0ParabolicCosetRows20261025a
open ImbalancedChen.Part3.ActualInfinityKloostermanSeed20261025a

/-- The actual Fourier-radial seed is integer-periodic, so it genuinely
descends to the existing parabolic coset quotient. -/
theorem fourierRadialSeed_integer_periodic (m : ℤ) (ψ : ℝ → ℂ) :
    ∀ k : ℤ, ∀ z : UpperHalfPlane,
      fourierRadialSeed m ψ ((k : ℝ) +ᵥ z) = fourierRadialSeed m ψ z := by
  intro k z
  have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
  rw [fourierRadialSeed_translate, hk]
  simp

def compactCosetSeed (N : ℕ) (m : ℤ) (ψ : ℝ → ℂ) (z : UpperHalfPlane) :
    GammaInfinityCosets N → ℂ :=
  periodicSeedOnCosets N (fourierRadialSeed m ψ) (fourierRadialSeed_integer_periodic m ψ) z

end
end ImbalancedChen.Part3.CompactParabolicNormalIndex20261025a
