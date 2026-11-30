import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart036 originalPart037 originalPart038 originalPart039 originalPart040 originalPart041 originalPart042 originalPart043 originalPart044 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part036_valid : Valid originalPart036 37748736 :=
  checkTree_sound _ _ (by decide)

theorem part037_valid : Valid originalPart037 38797312 :=
  checkTree_sound _ _ (by decide)

theorem part038_valid : Valid originalPart038 39845888 :=
  checkTree_sound _ _ (by decide)

theorem part039_valid : Valid originalPart039 40894464 :=
  checkTree_sound _ _ (by decide)

theorem part040_valid : Valid originalPart040 41943040 :=
  checkTree_sound _ _ (by decide)

theorem part041_valid : Valid originalPart041 42991616 :=
  checkTree_sound _ _ (by decide)

theorem part042_valid : Valid originalPart042 44040192 :=
  checkTree_sound _ _ (by decide)

theorem part043_valid : Valid originalPart043 45088768 :=
  checkTree_sound _ _ (by decide)

theorem part044_valid : Valid originalPart044 46137344 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
