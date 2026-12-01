import ImbalancedChen.P5OriginalRestoreStream

/-! First concrete kernel-checked entries for the exact integer stream.
These are not the full source total. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem firstNonzeroBoxFloor :
    fastBoxFloor ![81,80,78,77] = 9047688793770 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem initialFourOuterChunk :
    fastChunk 39 43 = 0 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem firstNonzeroInnerChunk :
    (∑ l ∈ Finset.Ico 36 78, fastBoxFloor ![81,80,78,l]) =
      9047688793770 := by decide

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
