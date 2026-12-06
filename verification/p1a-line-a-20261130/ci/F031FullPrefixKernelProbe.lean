import ImbalancedChen.P2OriginalCompactPrimitive2DFast
open ImbalancedChen.P2OriginalCompactPrimitive2DFast
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 3000000 in
theorem fullPrefixComputed :
    fastPrimitive 163840 = (3203032806829737077676944,3203032813715287682814504) := by
  decide +kernel
#print axioms fullPrefixComputed
