import ImbalancedChen.Part3ActualParabolicIncomingAsymptotic
import ImbalancedChen.Part3ActualCharacterCuspExpansion

/-! Physical outgoing-to-observing-frame identification of the original
displayed oldform cusp coefficient in its defining real half-plane. -/
namespace ImbalancedChen.Part3.ActualParabolicIncoming20261110

noncomputable section
open Set Filter Topology Matrix Matrix.SpecialLinearGroup Complex UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCharacterCuspExpansion20261110 OriginalCharacterPairDilation20261102s
open CharacterEisensteinGrowingHeight20261026b Gamma0GeneralCuspWidth20261025a
open Gamma0GeneralCuspUnitPeriod20261025a NativeAllCuspEisenstein20261026b
open private width_left width_right from ImbalancedChen.Part3NativeAllCuspFrameCovariance

/-- The displayed coefficients of the original oldform are the physical
incoming amplitudes at every normalized integral observing frame. -/
theorem oldform_incoming {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (B : ℕ+)
    (N : ℕ) [NeZero N] (hN : 0 < N) (hle : q^2*(B : ℕ) ∣ N)
    (s : ℝ) (hs : 1 < s) (x : ℝ) (g : SL(2,ℤ)) :
    Tendsto (fun y : ℝ => characterLatticeOldform hq χ B (s : ℂ)
        (normalizedScaling N hN g • cuspPoint x y) / ((y^s : ℝ) : ℂ))
      atTop (𝓝 (cuspCoefficient hq χ B N g (s : ℂ))) := by
  let a := rowClass N (matrixRow g⁻¹)
  let f := classFrame a
  have he : rowClass N (matrixRow g⁻¹) = rowClass N (matrixRow f⁻¹) := by
    change a = rowClass N (matrixRow (classFrame a)⁻¹)
    rw [classFrame_row]
    exact (Quotient.out_eq a).symm
  obtain ⟨γ,k,hk⟩ := (frames_same_class_iff N g f).mp he
  have hw : cuspWidth N f = cuspWidth N g := by
    rw [hk,width_right,width_left N hN γ g]
  obtain ⟨δ,hδ⟩ := Quotient.exact he
  have hx : cuspCoefficient hq χ B N f (s : ℂ) = cuspCoefficient hq χ B N g (s : ℂ) := by
    simp only [cuspCoefficient,hw,← hδ,
      ActualCharacterCuspRowReduction20261110.rowWeight_invariant hq χ B N hle]
  have H := parabolic_combination_incoming N hN
    (fun b => cuspCoefficient hq χ B N (classFrame b) (s : ℂ)) g s hs x
  rw [← hx]
  simpa only [← actual_oldform_eq_finite_cusp_sum hq χ B N hle (s : ℂ) (by simpa using hs)] using H

end
end ImbalancedChen.Part3.ActualParabolicIncoming20261110
