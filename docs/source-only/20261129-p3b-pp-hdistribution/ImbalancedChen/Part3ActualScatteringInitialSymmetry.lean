import ImbalancedChen.Part3ActualNativeScatteringConstant
import ImbalancedChen.Part3ActualScatteringResidueReciprocity

/-! The actual two-cusp scattering entry inherits the literal finite
residue reciprocity with the original symmetric product of widths. -/
namespace ImbalancedChen.Part3.ActualScatteringResidueReciprocity20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
open Gamma0GeneralCuspWidth20261025a NativeCuspScatteringDirichlet20261027
open ActualNativeScatteringConstant20261110

theorem initial_entry_symmetric (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ) :
    scatteringEntry N g h s = scatteringEntry N h g s := by
  have HW : scatteringWidthFactor N g h s = scatteringWidthFactor N h g s := by
    unfold scatteringWidthFactor
    rw [add_comm (Real.log (cuspWidth N g : ℝ)) _]
  have HC : scatteringCoeffComplex N g h = scatteringCoeffComplex N h g := by
    funext c
    exact congrArg (fun n : ℕ => (n : ℂ)) (scattering_count_reciprocal N hN g h c)
  rw [scatteringEntry,scatteringEntry,scatteringDirichletSeries,scatteringDirichletSeries,HW,HC]

end
end ImbalancedChen.Part3.ActualScatteringResidueReciprocity20261110
