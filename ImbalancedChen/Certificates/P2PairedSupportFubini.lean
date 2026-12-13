import ImbalancedChen.Certificates.P2PairedSupportFubiniCore
import ImbalancedChen.Certificates.PairedV2FullCertificate

namespace ImbalancedChen.Certificates.PairedV2.FullMask.P2PairedSupportFubini

open P2AdoptedUnion

noncomputable section

/-- Unconditional numerical enclosure of the genuine union integral. -/
theorem union_actual_enclosure :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤
        P2AdoptedUnion.unionIntegral ∧
      P2AdoptedUnion.unionIntegral ≤
        (55858409959907296 / 100000000000000000000 : ℝ) := by
  rw [unionIntegral_eq_integral]
  exact integral_bounds

end

end ImbalancedChen.Certificates.PairedV2.FullMask.P2PairedSupportFubini
