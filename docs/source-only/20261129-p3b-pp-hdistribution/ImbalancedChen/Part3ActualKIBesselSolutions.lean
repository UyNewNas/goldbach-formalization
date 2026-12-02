import ImbalancedChen.Part3ComplexBesselAbelBasis
import ImbalancedChen.Part3ComplexOrderKQODE
import ImbalancedChen.Part3GeneralIQODE

/-!
# Positive-axis modified Bessel equations for the actual K integral and I series

The solution declarations from `Part3ActualComplexKIBasis` needed by
the original real-order tail classifier.
-/

namespace ImbalancedChen.Part3.ActualComplexKIBasis

noncomputable section
open ComplexBesselAbelBasis ComplexOrderKBridgeSourceOnly ComplexOrderKQCalculus
open ComplexOrderKQODE GeneralComplexISeriesSourceOnly GeneralIQODE20261025a

theorem actualK_positiveBesselSolution (ν : ℂ) :
    PositiveBesselSolution ν (complexOrderK ν) := by
  intro q hq
  exact ⟨(complexOrderK_hasDerivAt_q ν hq).differentiableAt.hasDerivAt,
    (deriv_complexOrderK_hasDerivAt_q ν hq).differentiableAt.hasDerivAt,
    complexOrderK_modifiedBessel_equation ν hq⟩

theorem actualI_positiveBesselSolution {ν : ℂ} (hν : -1 < ν.re) :
    PositiveBesselSolution ν (generalI ν) := by
  intro q hq
  exact ⟨(generalI_hasDerivAt hν hq).differentiableAt.hasDerivAt,
    (deriv_generalI_hasDerivAt hν hq).differentiableAt.hasDerivAt,
    generalI_modifiedBessel_equation hν hq⟩

end

end ImbalancedChen.Part3.ActualComplexKIBasis
