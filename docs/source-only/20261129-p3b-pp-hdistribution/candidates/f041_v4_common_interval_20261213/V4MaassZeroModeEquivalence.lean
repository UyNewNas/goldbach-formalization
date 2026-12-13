import V4MaassZeroHeight

/-! F041.M.test: exact equivalence between the actual all-frame cusp
annihilator and almost-everywhere vanishing of its physical zero Fourier
rows. The forward implication uses the log-test/Jacobian route; the
reverse implication is the original physical pairing identity. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped MatrixGroups UpperHalfPlane
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b NormalizedCuspCompactPoincare20261026b
open ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
open NormalizedCuspCompactFourierFubini20261026b

theorem v4_cuspSubspace_of_zero_fourier_ae
    (N : ℕ) [NeZero N] (V : QuotientL2 N)
    (hzero : ∀ g : SL(2,ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      frameFourier N (NeZero.pos N) g V 0 y = 0) :
    V ∈ allFrameCuspSubspace N (NeZero.pos N) := by
  rw [mem_allFrameCuspSubspace_iff]
  intro g ψ
  rw [frameZeroSeedL2_inner_eq_fourier N (NeZero.pos N) g ψ V]
  have hz := hzero g
  have hfun :
      (fun y : ℝ => ((y⁻¹)^2 : ℝ) •
        (star (ψ.toFun y) * frameFourier N (NeZero.pos N) g V 0 y)) =ᵐ[
          (volume : Measure ℝ).restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [hz] with y hy
    simp [hy]
  calc
    _ = ∫ y in Ioi (0 : ℝ), (0 : ℂ) :=
      integral_congr_ae hfun
    _ = 0 := by simp

theorem v4_allFrameCuspSubspace_iff_zero_fourier_ae
    (N : ℕ) [NeZero N] (V : QuotientL2 N) :
    V ∈ allFrameCuspSubspace N (NeZero.pos N) ↔
      ∀ g : SL(2,ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        frameFourier N (NeZero.pos N) g V 0 y = 0 := by
  constructor
  · intro hV g
    exact v4_actual_frameFourier_zero_ae_of_cuspSubspace N g V hV
  · exact v4_cuspSubspace_of_zero_fourier_ae N V

#print axioms v4_cuspSubspace_of_zero_fourier_ae
#print axioms v4_allFrameCuspSubspace_iff_zero_fourier_ae
end
end ImbalancedChen.Part3.M001
