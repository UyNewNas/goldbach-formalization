import ImbalancedChen.P3BOriginalFull87HistoricalFirst
import ImbalancedChen.P3BOriginalFull87TagPreservesFirst
import ImbalancedChen.P3BTaggedHighConductorUpperTerminal

/-! Validation-only joint-context examples. No production declaration or
new premise is introduced. Compilation status is NOT_RUN until a real
compiler receipt is recorded. -/

namespace ImbalancedChen

example (r n : ℕ) (d : P5OriginalCommonRefinedConstructor.OriginalData)
    (m N p : ℕ) :
    P1Full87ActualCompilerReads.keep (P4AOriginalFull87HistoryCore.width r) n d m N [p] = true ↔
      P3BActualTaggedRankTwo.historicalFirstTests (d.e : ℝ) d.m N p :=
  P3BOriginalFull87FirstPrefix.keep_singleton_iff_historicalFirstTests r n d m N p

example (r n : ℕ) (d : P5OriginalCommonRefinedConstructor.OriginalData)
    (m N cap : ℕ) (w z : ℝ) :
    P3BActualTaggedRankTwo.preservesFirst N cap w z
      (P1Full87ActualCompilerReads.keep (P4AOriginalFull87HistoryCore.width r) n d m N)
      (P1Full87ActualCompilerReads.tag (P4AOriginalFull87HistoryCore.width r) n d m N) :=
  P3BOriginalFull87FirstPrefix.tag_preservesFirst r n d m N cap w z

#check P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above

end ImbalancedChen
