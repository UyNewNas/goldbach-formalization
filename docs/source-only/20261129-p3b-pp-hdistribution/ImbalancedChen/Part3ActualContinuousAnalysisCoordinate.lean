import ImbalancedChen.Part3ActualLogHorocycleAdjoint

/-! The original ambient angular analysis map before identifying its
coordinates for particular spatial packets. -/
namespace ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112

noncomputable section
open AngularFourierUnitary20261026b ActualLogHorocycleAdjoint20261112
open ActualCuspDenominatorClasses20261110 Gamma0ActualConstantMode20261025a

def analysis (N : ℕ) [NeZero N] (a : Parameters N) (v : QuotientL2 N) : AngularL2 :=
  angularFourierUnitary ((synthesis N (parameterFrame a)).adjoint v)

end
end ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112
