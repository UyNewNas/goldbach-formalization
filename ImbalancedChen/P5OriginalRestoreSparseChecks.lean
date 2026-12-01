import ImbalancedChen.P5OriginalRestoreSparse

/-! Concrete sparse witnesses. All entries checked by the kernel.
No complete source-total assertion is made. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

def restoreSparse16 : List ℕ :=
  [194440378,196521146,196537402,196553658,196554041,221917999,226128814,226145070,
    226145453,228242605,228258861,230339629,230355885,230372141,230372524,232485932]

theorem restoreSparse16_check : sparseRestoreCheck restoreSparse16 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem restoreSparse16_value : sparseRestoreFloor restoreSparse16 = 3419924127109507272 := by decide

theorem restoreSparse16_bound : 3419924127109507272 ≤ sourceRestoreTotal := by
  rw [← restoreSparse16_value]
  exact sparseRestoreFloor_le restoreSparse16 restoreSparse16_check

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

