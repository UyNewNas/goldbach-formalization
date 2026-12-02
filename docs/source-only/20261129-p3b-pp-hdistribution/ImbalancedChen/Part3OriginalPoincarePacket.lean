import ImbalancedChen.Part3OriginalPoincareFrame
import ImbalancedChen.Part3OriginalScaledSeed

/-! The actual original finite marked spatial packet. -/

namespace ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110

noncomputable section
open Gamma0QuotientCellPushforward20261025a
open ActualContinuousPoincarePairing20261110

def packet (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ)
    (ψ : ℝ → ℂ) (u : Gamma0OrbitSpace N) : ℂ :=
  ∑ b ∈ S,star (w b)*originalPoincare N one (ind b) (scaledSeed (ind b) ψ) u

end
end ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
