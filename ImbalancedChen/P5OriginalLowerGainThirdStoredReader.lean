import ImbalancedChen.Certificates.OriginalNodeArraysV1.All40CheckedTable

/-! The original immutable Q112 table used to check the full third gain. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate

open OriginalU2CoupledRecurrenceSourceOnly
open OriginalU2StoredNodeBlockCheckerSourceOnly (assembledRead)
open OriginalU2All40CheckedTable20261024wSourceOnly (literalBlocks literalBlocks_read_eq_original)

noncomputable def storedReader : ℕ → OriginalNode := assembledRead literalBlocks

theorem storedReader_eq_original : ∀ i ≤ 196609, storedReader i = originalFinalNodes i :=
  fun i _ => congrFun literalBlocks_read_eq_original i

end ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate
