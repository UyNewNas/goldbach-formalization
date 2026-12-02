import ImbalancedChen.P2OriginalCompactQ80FixedBindings

/-! Exact original odd-21 first-integral upper integer, not an independently
substituted endpoint. The rational series and its final rounding are checked
against the original source definitions. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericFirstBounds
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80FixedBindingsSourceOnly.First
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem partialUpperQ_exact :
    partialUpperQ = (39179808794526877810710483983811860703785443973659270555438270983352308504680649 / 51538179416084737990286438046476898107786657199369528825627639889717102050781250000 : ℚ) := by
  norm_num [partialUpperQ, firstSeries, theta, rho]

set_option maxRecDepth 12000 in
theorem firstBounds_upper_exact : firstBounds.upper = 919036780031958137216 := by
  rw [firstBounds_upper_eq_point,partialUpperQ_exact]
  norm_num [I80.point,I80.ofEnclosure,
    Certificates.P2DirectedLogRounding.Enclosure.point,Q]

theorem originalFirstIntegral_le_exact_firstBounds :
    P2FirstIntegralSeriesSourceOnly.originalFirstIntegral ≤ val 919036780031958137216 := by
  rw [←firstBounds_upper_exact]
  exact originalFirstIntegral_le_firstBounds_upper

end ImbalancedChen.P2OriginalCompactQ80NumericFirstBounds
