import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0188To0191
import ImbalancedChen.P2OriginalCompactQ80NumericInitialGuardsFour
import ImbalancedChen.P2OriginalCompactQ80FixedBindings

/-! Original exact D(5) node and integer anchor; no assumed numerical value. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes

theorem dInteger_five_exact : dInteger 5 = 1187389491919293292698 := by
  rw [dInteger,show (5*16384 : ℕ)=81920 by decide,sourceTable_81920]
  rfl

theorem dInteger_five_positive : 0 < dInteger 5 := by
  rw [dInteger_five_exact]
  decide

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
