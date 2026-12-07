import ImbalancedChen.P1Full87ActualCompilerReads

/-! The original Full87 policy inherits the literal historical tests at
its singleton prefix. Later finite fallback, sixth and eighth actions
do not alter that decision. The historical mesh is d.m, distinct from
the finite fallback mesh m in the actual keep predicate. The conclusion
is the literal body of the existing B historicalFirstTests predicate. -/

namespace ImbalancedChen.P3BOriginalFull87FirstPrefix

noncomputable section
open P5OriginalCommonRefinedConstructor (OriginalData)
open P4AOriginalFull87HistoryCore (width)

/-- The hfirst interface for the unchanged original Full87 family. -/
theorem keep_singleton_iff_historicalFirstTests
    (r n : ℕ) (d : OriginalData) (m N p : ℕ) :
    P1Full87ActualCompilerReads.keep (width r) n d m N [p] = true ↔
      ordinaryRosserPrefixAdmissible false
        ((N : ℝ) ^ HistoricalThirdCoarse.initial (d.e : ℝ)) [p] ∧
        HistoricalThirdCoarse.firstStop (d.e : ℝ) d.m N [p] := by
  classical
  change P1Full87ActualFiniteEighth.policy (width r) n d m N true false [p] = true ↔ _
  rw [P1Full87ActualFiniteEighth.through_eight
    (width r) n d m N true false [p] (by simp)]
  change P1HistoricalFifthFiniteFallbackLaterPreservation.splice6 d m N true
    (P1HistoricalFifthFiniteFallbackLaterPreservation.complete6
      P1SavedSixthFirstKeyBinding.actualSaved d m N true) false [p] = true ↔ _
  rw [P1HistoricalFifthFiniteFallbackLaterPreservation.splice6_through
    d m N true _ false [p] (by simp)]
  simp only [P1HistoricalFifthFiniteFallbackLateLedger.policy5,
    firstExitDepthSplicePolicy, List.length_singleton,
    if_pos (by decide : 1 ≤ 4), P1HistoricalFifthFiniteFallbackLateLedger.parent]
  rw [P1HistoricalFifthFiniteFallbackSignedTree.base_through_two
    d m (N : ℝ) true false [p] (by simp)]
  change HistoricalThirdCoarse.policy (d.e : ℝ) d.chi d.m d.omega
    (N : ℝ) false [p] = true ↔ _
  rw [HistoricalThirdCoarse.policy_through_two
    (d.e : ℝ) d.chi d.m d.omega (N : ℝ) false [p] (by simp)]
  simp [HistoricalThirdCoarse.initialPolicy, oddFirstExitPolicy]

end
end ImbalancedChen.P3BOriginalFull87FirstPrefix
