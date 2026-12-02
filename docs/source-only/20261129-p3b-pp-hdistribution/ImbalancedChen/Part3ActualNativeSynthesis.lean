import ImbalancedChen.Part3ActualContinuousGeneratorColumns

/-! The finite native Hilbert synthesis on the original physical quotient. -/
namespace ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112

noncomputable section
open scoped MatrixGroups BigOperators
open AngularFourierUnitary20261026b ActualLogHorocycleAdjoint20261112
open ActualContinuousGeneratorColumns20261112
open ActualCuspDenominatorClasses20261110 Gamma0ActualConstantMode20261025a

def nativeSynthesis (N : ℕ) [NeZero N] (h : Parameters N → AngularL2) : QuotientL2 N :=
  (1/2 : ℂ) • ∑ a : Parameters N, synthesis N (parameterFrame a) (angularFourierUnitary.symm (h a))

end
end ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112
