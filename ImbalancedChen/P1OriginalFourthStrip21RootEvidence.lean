import ImbalancedChen.P1OriginalFourthIndexedRootBatches

/-! Actual sparse root groups from original strip 21. Each independently
checked batch refers to the exact original row positions within the
indexed archive. -/

namespace ImbalancedChen.P1OriginalFourthStrip21RootEvidence

open P1OriginalFourthIndexedRootBatches
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthArchiveWireSource


def firstBatch : List RootIndices := [
  (![21, 18, 17, 15], [6928, 6940, 6965, 6999, 10554, 10557, 10558, 10564, 10567, 10578, 10582, 10593, 10595]),
  (![21, 18, 18, 15], [4555, 6826, 6834, 6944, 6950, 6951, 6969, 6975, 6979, 6980, 7005, 7010, 10568, 10569, 10583, 10597]),
  (![21, 19, 19, 17], [2304, 2318, 2319, 2322, 2325, 2326, 2327, 2330, 3138, 3160, 3161, 3165, 3166, 3169, 4640, 4671, 4674, 4678, 4679, 7088, 7133, 7138, 7141]),
  (![21, 19, 19, 19], [2316, 2317, 2321, 2324, 2329, 3158, 3159, 3163, 3164, 3168, 4668, 4669, 4673, 4676, 4681, 7130, 7131, 7135, 7136, 7140]),
  (![21, 20, 17, 16], [6872, 7144, 7145, 7147, 7148, 7217, 7219, 10628, 10629, 10631, 10633]),
  (![21, 20, 17, 17], [4454, 4683, 4684, 4685, 4749, 4750, 4842, 4873, 6871, 6873, 6875, 6876, 7142, 7143, 7146, 7149, 7216, 7218, 7220, 7221, 7355, 7356, 7357, 7591, 10627, 10630, 10632])
]

def secondBatch : List RootIndices := [
  (![21, 20, 20, 11], [2889, 2932, 2989, 3751, 3772, 3773, 3812, 3877, 5300, 5320, 5321, 5322, 5323, 5324, 5427, 5431, 7771, 7812, 7833, 7834, 7944]),
  (![21, 20, 20, 20], [2628, 2869, 2930, 2931, 3497, 3750, 3810, 3811, 5030, 5299, 5367, 5368, 7526, 7811, 7877, 7878]),
  (![21, 21, 18, 14], [6049, 6667, 8458, 8572, 8588, 8589, 9213, 9214, 9215, 9218, 9395, 9411, 9412, 9413, 9414, 9415, 10251, 10252, 10253, 10256]),
  (![21, 21, 19, 11], [6181, 6691, 8690, 8728, 9241, 9502, 9540, 9554, 9555, 9556, 9557, 10279]),
  (![21, 21, 20, 9], [5816, 6345, 6442, 6443, 6444, 8349, 8898, 8899, 8900, 9789, 9790, 9891, 9892, 9893, 9894]),
  (![21, 21, 21, 9], [6541, 6542, 6543, 6544, 6545, 6546, 6547, 10001, 10002, 10003, 10004, 10005, 10119, 10120, 10121, 10122, 10123, 10124])
]

def selectedEntries : List RootIndices := firstBatch ++ secondBatch

theorem firstBatch_checked : batchCheck 2210 8462 firstBatch = true := by decide

theorem secondBatch_checked : batchCheck 2210 8462 secondBatch = true := by decide

private theorem bothChecked : batchCheck 2210 8462 selectedEntries = true :=
  batchCheck_append 2210 8462 firstBatch secondBatch firstBatch_checked secondBatch_checked

theorem selectedPositions :
    (selectedEntries.flatMap Prod.snd).length = 212 ∧
      (selectedEntries.flatMap Prod.snd).Nodup := by
  decide

theorem selectedRows_source (group : RootIndices) (hg : group ∈ selectedEntries)
    (i : ℕ) (hi : i ∈ group.2) :
    2210 ≤ i ∧ i < 10672 ∧ ∃ r,
      originalFourthWireRows[i]? = some r ∧ readIndexedRow i = some r ∧ r ∈ (rootRows group).2 :=
  batch_source_exact 2210 8462 selectedEntries bothChecked group hg i hi

theorem selectedRows_halfOpen_disjoint :
    ((selectedEntries.map rootRows).flatMap Prod.snd).Pairwise Sep :=
  batch_halfOpen_disjoint 2210 8462 selectedEntries bothChecked (by decide)

end ImbalancedChen.P1OriginalFourthStrip21RootEvidence
