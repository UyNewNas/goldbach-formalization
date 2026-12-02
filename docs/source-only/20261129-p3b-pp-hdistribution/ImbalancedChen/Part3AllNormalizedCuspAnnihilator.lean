import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The actual Hilbert annihilator of the normalized zero mode in every
integral cusp frame, using the original compact height vectors. -/
namespace ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualInfinityCuspAnnihilator20261026b
open Gamma0ComplexL1PoincareUnfolding20261025a NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b

def allFrameCuspSubspace (N : ℕ) [NeZero N] (hN : 0 < N) : Submodule ℂ (QuotientL2 N) :=
  ⨅ g : SL(2, ℤ), ⨅ ψ : HeightSeed, (ℂ ∙ frameZeroSeedL2 N hN g ψ)ᗮ

theorem mem_allFrameCuspSubspace_iff (N : ℕ) [NeZero N] (hN : 0 < N)
    (v : QuotientL2 N) : v ∈ allFrameCuspSubspace N hN ↔
      ∀ (g : SL(2, ℤ)) (ψ : HeightSeed), inner ℂ (frameZeroSeedL2 N hN g ψ) v = 0 := by
  simp only [allFrameCuspSubspace, Submodule.mem_iInf,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem allFrameCuspSubspace_closed (N : ℕ) [NeZero N] (hN : 0 < N) :
    IsClosed (allFrameCuspSubspace N hN : Set (QuotientL2 N)) := by
  simp only [allFrameCuspSubspace, Submodule.iInf_orthogonal]
  exact Submodule.isClosed_orthogonal _

theorem frameZeroSeedL2_inner_eq_fourier (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) (ψ : HeightSeed) (v : QuotientL2 N) :
    inner ℂ (frameZeroSeedL2 N hN g ψ) v =
      ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y) * frameFourier N hN g v 0 y) := by
  rw [L2.inner_def, ← framePoincare_pairing_eq_fourier N hN g 0 ψ.toFun
    ψ.continuous ψ.compact ψ.positive v (Lp.memLp v)]
  apply integral_congr_ae
  filter_upwards [frameZeroSeedL2_ae N hN g ψ] with q hq
  simp only [RCLike.inner_apply', ← Complex.star_def, hq]

end
end ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b
