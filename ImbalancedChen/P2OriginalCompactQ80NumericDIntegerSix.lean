import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0240To0255
import ImbalancedChen.P2OriginalCompactQ80NumericDIntegerFive

/-! Original exact D(6) node and integer anchor, certified against sourceTable. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes

theorem dInteger_six_exact : dInteger 6 = 71473294752342074587 := by
  rw [dInteger,show (6*16384 : ℕ)=98304 by decide,sourceTable_98304]
  rfl

theorem dInteger_six_positive : 0 < dInteger 6 := by
  rw [dInteger_six_exact]
  decide

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
