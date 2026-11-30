import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart018 originalPart019 originalPart020 originalPart021 originalPart022 originalPart023 originalPart024 originalPart025 originalPart026 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part018_valid : Valid originalPart018 18874368 :=
  checkTree_sound _ _ (by decide)

theorem part019_valid : Valid originalPart019 19922944 :=
  checkTree_sound _ _ (by decide)

theorem part020_valid : Valid originalPart020 20971520 :=
  checkTree_sound _ _ (by decide)

theorem part021_valid : Valid originalPart021 22020096 :=
  checkTree_sound _ _ (by decide)

theorem part022_valid : Valid originalPart022 23068672 :=
  checkTree_sound _ _ (by decide)

theorem part023_valid : Valid originalPart023 24117248 :=
  checkTree_sound _ _ (by decide)

theorem part024_valid : Valid originalPart024 25165824 :=
  checkTree_sound _ _ (by decide)

theorem part025_valid : Valid originalPart025 26214400 :=
  checkTree_sound _ _ (by decide)

theorem part026_valid : Valid originalPart026 27262976 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
