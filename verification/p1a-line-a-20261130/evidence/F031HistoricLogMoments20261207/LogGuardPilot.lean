import ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments
open ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem logGuardPilot : logGuard (1/100:ℚ) (1617/102400:ℚ) := by
  unfold logGuard
  decide +kernel
#print axioms logGuardPilot
