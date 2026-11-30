import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart045 originalPart046 originalPart047 originalPart048 originalPart049 originalPart050 originalPart051 originalPart052 originalPart053 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part045_valid : Valid originalPart045 47185920 :=
  checkTree_sound _ _ (by decide)

theorem part046_valid : Valid originalPart046 48234496 :=
  checkTree_sound _ _ (by decide)

theorem part047_valid : Valid originalPart047 49283072 :=
  checkTree_sound _ _ (by decide)

theorem part048_valid : Valid originalPart048 50331648 :=
  checkTree_sound _ _ (by decide)

theorem part049_valid : Valid originalPart049 51380224 :=
  checkTree_sound _ _ (by decide)

theorem part050_valid : Valid originalPart050 52428800 :=
  checkTree_sound _ _ (by decide)

theorem part051_valid : Valid originalPart051 53477376 :=
  checkTree_sound _ _ (by decide)

theorem part052_valid : Valid originalPart052 54525952 :=
  checkTree_sound _ _ (by decide)

theorem part053_valid : Valid originalPart053 55574528 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
