import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart009 originalPart010 originalPart011 originalPart012 originalPart013 originalPart014 originalPart015 originalPart016 originalPart017 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part009_valid : Valid originalPart009 9437184 :=
  checkTree_sound _ _ (by decide)

theorem part010_valid : Valid originalPart010 10485760 :=
  checkTree_sound _ _ (by decide)

theorem part011_valid : Valid originalPart011 11534336 :=
  checkTree_sound _ _ (by decide)

theorem part012_valid : Valid originalPart012 12582912 :=
  checkTree_sound _ _ (by decide)

theorem part013_valid : Valid originalPart013 13631488 :=
  checkTree_sound _ _ (by decide)

theorem part014_valid : Valid originalPart014 14680064 :=
  checkTree_sound _ _ (by decide)

theorem part015_valid : Valid originalPart015 15728640 :=
  checkTree_sound _ _ (by decide)

theorem part016_valid : Valid originalPart016 16777216 :=
  checkTree_sound _ _ (by decide)

theorem part017_valid : Valid originalPart017 17825792 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
