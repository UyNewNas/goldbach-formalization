import ImbalancedChen.F073Auto.Block000
import ImbalancedChen.F073Auto.Block001
import ImbalancedChen.F073Auto.Block002
import ImbalancedChen.F073Auto.Block003
import ImbalancedChen.F073Auto.Block004
import ImbalancedChen.F073Auto.Block005
import ImbalancedChen.F073Auto.Block006
import ImbalancedChen.F073Auto.Block007
import ImbalancedChen.F073Auto.Block008
import ImbalancedChen.F073Auto.Block009
import ImbalancedChen.F073Auto.Block010
import ImbalancedChen.F073Auto.Block011
import ImbalancedChen.F073Auto.Block012
import ImbalancedChen.F073Auto.Block013
import ImbalancedChen.F073Auto.Block014
import ImbalancedChen.F073Auto.Block015
import ImbalancedChen.F073Auto.Block016
import ImbalancedChen.F073Auto.Block017
import ImbalancedChen.F073Auto.Block018
import ImbalancedChen.F073Auto.Block019
import ImbalancedChen.F073Auto.Block020
import ImbalancedChen.F073Auto.Block021
import ImbalancedChen.F073Auto.Block022
import ImbalancedChen.F073Auto.Block023
import ImbalancedChen.F073Auto.Block024
import ImbalancedChen.F073Auto.Block025
import ImbalancedChen.F073Auto.Block026
import ImbalancedChen.F073Auto.Block027
import ImbalancedChen.F073Auto.Block028
import ImbalancedChen.F073Auto.Block029
import ImbalancedChen.F073Auto.Block030
import ImbalancedChen.F073Auto.Block031
import ImbalancedChen.F073Auto.Block032
import ImbalancedChen.F073Auto.Block033
import ImbalancedChen.F073Auto.Block034
import ImbalancedChen.F073Auto.Block035
import ImbalancedChen.F073Auto.Block036
import ImbalancedChen.F073Auto.Block037
import ImbalancedChen.F073Auto.Block038
import ImbalancedChen.F073Auto.Block039
import ImbalancedChen.F073Auto.Block040
import ImbalancedChen.F073Auto.Block041
import ImbalancedChen.F073Auto.Block042
import ImbalancedChen.F073Auto.Block043
import ImbalancedChen.F073Auto.Block044
import ImbalancedChen.F073Auto.Block045
import ImbalancedChen.F073Auto.Block046
import ImbalancedChen.F073Auto.Block047
import ImbalancedChen.F073Auto.Block048
import ImbalancedChen.P5OriginalRestoreCached512

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

def f073FullBatch : RestoreBatch 0 253407787 :=
  (((((f073Block000).append ((f073Block001).append (f073Block002))).append ((f073Block003).append ((f073Block004).append (f073Block005)))).append (((f073Block006).append ((f073Block007).append (f073Block008))).append ((f073Block009).append ((f073Block010).append (f073Block011))))).append ((((f073Block012).append ((f073Block013).append (f073Block014))).append ((f073Block015).append ((f073Block016).append (f073Block017)))).append (((f073Block018).append ((f073Block019).append (f073Block020))).append ((f073Block021).append ((f073Block022).append (f073Block023)))))).append (((((f073Block024).append ((f073Block025).append (f073Block026))).append ((f073Block027).append ((f073Block028).append (f073Block029)))).append (((f073Block030).append ((f073Block031).append (f073Block032))).append ((f073Block033).append ((f073Block034).append (f073Block035))))).append ((((f073Block036).append ((f073Block037).append (f073Block038))).append ((f073Block039).append ((f073Block040).append (f073Block041)))).append (((f073Block042).append ((f073Block043).append (f073Block044))).append (((f073Block045).append (f073Block046)).append ((f073Block047).append (f073Block048))))))

theorem f073FullBatch_value : f073FullBatch.value = 5787800659451056596191 := by
  simp only [f073FullBatch,RestoreBatch.append_value,f073Block000_value,f073Block001_value,f073Block002_value,f073Block003_value,f073Block004_value,f073Block005_value,f073Block006_value,f073Block007_value,f073Block008_value,f073Block009_value,f073Block010_value,f073Block011_value,f073Block012_value,f073Block013_value,f073Block014_value,f073Block015_value,f073Block016_value,f073Block017_value,f073Block018_value,f073Block019_value,f073Block020_value,f073Block021_value,f073Block022_value,f073Block023_value,f073Block024_value,f073Block025_value,f073Block026_value,f073Block027_value,f073Block028_value,f073Block029_value,f073Block030_value,f073Block031_value,f073Block032_value,f073Block033_value,f073Block034_value,f073Block035_value,f073Block036_value,f073Block037_value,f073Block038_value,f073Block039_value,f073Block040_value,f073Block041_value,f073Block042_value,f073Block043_value,f073Block044_value,f073Block045_value,f073Block046_value,f073Block047_value,f073Block048_value]

def f073OldCodes : List ℕ := preparedCodes (scalarPreparedRows scalar128) ++
  preparedCodes (scalarPreparedRows cached512Rows)

theorem f073FullBatch_old : f073FullBatch.oldCodes = f073OldCodes := by
  simp only [f073FullBatch,RestoreBatch.append_oldCodes,f073Block000_old,f073Block001_old,f073Block002_old,f073Block003_old,f073Block004_old,f073Block005_old,f073Block006_old,f073Block007_old,f073Block008_old,f073Block009_old,f073Block010_old,f073Block011_old,f073Block012_old,f073Block013_old,f073Block014_old,f073Block015_old,f073Block016_old,f073Block017_old,f073Block018_old,f073Block019_old,f073Block020_old,f073Block021_old,f073Block022_old,f073Block023_old,f073Block024_old,f073Block025_old,f073Block026_old,f073Block027_old,f073Block028_old,f073Block029_old,f073Block030_old,f073Block031_old,f073Block032_old,f073Block033_old,f073Block034_old,f073Block035_old,f073Block036_old,f073Block037_old,f073Block038_old,f073Block039_old,f073Block040_old,f073Block041_old,f073Block042_old,f073Block043_old,f073Block044_old,f073Block045_old,f073Block046_old,f073Block047_old,f073Block048_old]
  decide +kernel

theorem f073OldValue_bound : 113139963634326591112 ≤ sparseRestoreFloor f073OldCodes := by
  have hc : sparseRestoreCheck (preparedCodes (scalarPreparedRows scalar128)) = true ∧
      (scalarPreparedRows scalar128).all preparedCheck = true := by
    simpa only [preparedBankCheck,Bool.and_eq_true] using scalarBankCheck_sound scalar128 scalar128_check
  have h128 := preparedTotal_eq_sparse _ hc.2
  have h512 := cachedPreparedTotal_le_sparse cached512Logs cached512CDF
    cached512Logs_check cached512CDF_check cached512Rows cached512Rows_check
  rw [scalar128_value] at h128
  rw [cached512_value] at h512
  rw [f073OldCodes,sparseRestoreFloor_append]
  exact Nat.add_le_add (le_of_eq h128) h512

theorem sourceRestoreTotal_bound : 5900940623085383187303 ≤ sourceRestoreTotal := by
  have hold : 113139963634326591112 ≤ sparseRestoreFloor f073FullBatch.oldCodes := by
    rw [f073FullBatch_old]
    exact f073OldValue_bound
  have h := f073FullBatch.finish _ hold
  rw [f073FullBatch_value] at h
  exact h

noncomputable section
open scoped BigOperators
open MeasureTheory
theorem sourceRestoreIntegral_bound : (5900940623085383187303:ℝ)/2^80 ≤
    ∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box) (qA1 box),
      restoreKernel (restoreCap box) t := by
  have h : (5900940623085383187303:ℝ) ≤ (sourceRestoreTotal:ℝ) := by exact_mod_cast sourceRestoreTotal_bound
  exact (div_le_div_of_nonneg_right h (by positivity)).trans sourceRestoreTotal_sound
end

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

open ImbalancedChen.P5OriginalRestoreThirdEnvelope
#print axioms f073FullBatch_value
#print axioms f073FullBatch_old
#print axioms f073OldValue_bound
#print axioms sourceRestoreTotal_bound
#print axioms sourceRestoreIntegral_bound
