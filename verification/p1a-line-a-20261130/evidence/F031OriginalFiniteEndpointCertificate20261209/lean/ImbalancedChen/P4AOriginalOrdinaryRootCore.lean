import ImbalancedChen.ActualThirdPrefixTailIntegralCore

/-! SOURCE-ONLY import extraction of the original ordinary Suzuki root.
The declaration retains its original namespace, normalization, rho and Theta. -/
namespace ImbalancedChen.P4ASameRhoCompact
noncomputable section
open MathlibNt.SieveTheory

def originalOrdinaryRoot : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / thirdPrefixRho) *
    suzukiContinuousUpperFactor (thirdPrefixTheta / thirdPrefixRho)

end
end ImbalancedChen.P4ASameRhoCompact
