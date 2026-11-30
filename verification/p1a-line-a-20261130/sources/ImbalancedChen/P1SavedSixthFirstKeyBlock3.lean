import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart027 originalPart028 originalPart029 originalPart030 originalPart031 originalPart032 originalPart033 originalPart034 originalPart035 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part027_valid : Valid originalPart027 28311552 :=
  checkTree_sound _ _ (by decide)

theorem part028_valid : Valid originalPart028 29360128 :=
  checkTree_sound _ _ (by decide)

theorem part029_valid : Valid originalPart029 30408704 :=
  checkTree_sound _ _ (by decide)

theorem part030_valid : Valid originalPart030 31457280 :=
  checkTree_sound _ _ (by decide)

theorem part031_valid : Valid originalPart031 32505856 :=
  checkTree_sound _ _ (by decide)

theorem part032_valid : Valid originalPart032 33554432 :=
  checkTree_sound _ _ (by decide)

theorem part033_valid : Valid originalPart033 34603008 :=
  checkTree_sound _ _ (by decide)

theorem part034_valid : Valid originalPart034 35651584 :=
  checkTree_sound _ _ (by decide)

theorem part035_valid : Valid originalPart035 36700160 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
