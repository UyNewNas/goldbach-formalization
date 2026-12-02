import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0304To0319
import ImbalancedChen.P2OriginalCompactQ80NumericDIntegerSix

/-! Original exact D(7) integer anchor, certified against the source table. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes

theorem dInteger_seven_exact : dInteger 7 = 3394324122325573502 := by
  rw [dInteger,show (7*16384 : ℕ)=114688 by decide,sourceTable_114688]
  rfl

theorem dInteger_seven_positive : 0 < dInteger 7 := by
  rw [dInteger_seven_exact]
  decide

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
