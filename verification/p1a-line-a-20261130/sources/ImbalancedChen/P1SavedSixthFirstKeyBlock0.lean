import ImbalancedChen.P1SavedSixthFirstKeyCheck
import ImbalancedChen.P4AOriginalSavedSixthArchive

/-! Kernel decisions on nine contiguous original NPY literal segments. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral
open private originalPart000 originalPart001 originalPart002 originalPart003 originalPart004 originalPart005 originalPart006 originalPart007 originalPart008 from ImbalancedChen.P4AOriginalSavedSixthArchive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part000_valid : Valid originalPart000 0 :=
  checkTree_sound _ _ (by decide)

theorem part001_valid : Valid originalPart001 1048576 :=
  checkTree_sound _ _ (by decide)

theorem part002_valid : Valid originalPart002 2097152 :=
  checkTree_sound _ _ (by decide)

theorem part003_valid : Valid originalPart003 3145728 :=
  checkTree_sound _ _ (by decide)

theorem part004_valid : Valid originalPart004 4194304 :=
  checkTree_sound _ _ (by decide)

theorem part005_valid : Valid originalPart005 5242880 :=
  checkTree_sound _ _ (by decide)

theorem part006_valid : Valid originalPart006 6291456 :=
  checkTree_sound _ _ (by decide)

theorem part007_valid : Valid originalPart007 7340032 :=
  checkTree_sound _ _ (by decide)

theorem part008_valid : Valid originalPart008 8388608 :=
  checkTree_sound _ _ (by decide)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
