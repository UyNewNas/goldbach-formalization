import ImbalancedChen.P3BActualModeMassNorm
import ImbalancedChen.P3BSignedDivisorMomentBudget

/-! A frequency-independent bound for the genuine separated mode,
using the same modulus coefficients and primitive coprime mean. -/

namespace ImbalancedChen.P3BActualFourierArithmeticEnvelope

noncomputable section
open Finset Part3
open P5Z.HBRightClosedDyadicRoles
open P3BActualSmoothFourierInsertion P3BActualModeMassNorm P3BSignedDivisorMomentBudget
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedModeError_le_divisor_moments
    (K N Y : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) (xi : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hN : 1 ≤ N) (hNY : N ≤ Y) (hR : 1 ≤ R) (hB : B ⊆ Icc 1 Y)
    (hQ : Q ⊆ Ioc 0 (Nat.floor R)) (hRho : ∀ q ∈ Q, ‖rho q‖ ≤ 1) :
    let L := 1 + Real.log (Y : ℝ)
    let A := 9 * (1 + Real.log (N : ℝ)) ^ 2
    let k := 2 * ((order 0).val + 1) + 2 * ((order 1).val + 1)
    ‖finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)‖ ≤
      A * (((Y : ℝ) * L ^ (k ^ 2 - 1) + 2 * ((Y : ℝ) * L ^ 3)) / 2) +
      A * ((Y : ℝ) * L ^ (k - 1)) * (1 + Real.log R) ^ 2 +
      A * (fouvryTau k N : ℝ) * R := by
  exact finiteProductSignedError_le_divisor_moments B Q N Y _ rho _ hN hNY (by omega)
    (by positivity) hR hB hQ hRho (fun m _ => norm_modeBlockMass_le_fouvryTau K N j order pair xi m)

end
end ImbalancedChen.P3BActualFourierArithmeticEnvelope
