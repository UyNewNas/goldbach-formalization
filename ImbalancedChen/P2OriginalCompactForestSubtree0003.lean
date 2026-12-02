import ImbalancedChen.P2OriginalCompactForestUpperAssembly
import ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003
import Mathlib.Tactic.FinCases

/-!
Actual complete F031 source subtree; finite structural candidate.
Frozen root 12, path RRLLRLLRRLLRRLRRLLLLRR.
Preorder bits [3864897, 3864902); leaves [1932449, 1932452).
All 3 leaf bounds are extracted from P2OriginalCompactQ80LeafUpperBenchmark0003.source_upper_le.
The generated proof performs no new numerical enclosure evaluation.
Both original source children and every midpoint-width guard are checked.
This is one subtree witness, not a full-forest or integral endpoint claim.
-/
namespace ImbalancedChen.P2OriginalCompactForestSubtree0003

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly
open P2OriginalCompactForestUpperAssembly

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] enclose

theorem source_tree_upper :
    ∃ tree : SourceTree enclose ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003Data.rootCell,
      upperSum (treeEntries tree) ≤ ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003Data.candidateUpperSum := by
  let c0000 : RawBox := (![155109949440, 122463191040, 67696066560], ![155835432960, 123188674560, 67947724800])
  let c0001 : RawBox := (![155109949440, 122463191040, 67696066560], ![155835432960, 122825932800, 67947724800])
  let c0002 : RawBox := (![155109949440, 122463191040, 67696066560], ![155472691200, 122825932800, 67947724800])
  let c0003 : RawBox := (![155472691200, 122463191040, 67696066560], ![155835432960, 122825932800, 67947724800])
  let c0004 : RawBox := (![155109949440, 122825932800, 67696066560], ![155835432960, 123188674560, 67947724800])
  have hRows := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003.source_upper_le
  simp only [ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003.rows, ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0003Data.rows,
    List.forall_mem_cons] at hRows
  rcases hRows with ⟨hRow0000, hRow0001, hRow0002, _⟩
  have hNode0002 : ∃ tree : SourceTree enclose c0002,
      upperSum (treeEntries tree) ≤ 9781565324087613 := by
    exact leaf_upper (enclose := enclose) c0002 9781565324087613 hRow0000
  have hNode0003 : ∃ tree : SourceTree enclose c0003,
      upperSum (treeEntries tree) ≤ 5908072301143980 := by
    exact leaf_upper (enclose := enclose) c0003 5908072301143980 hRow0001
  have hNode0001 : ∃ tree : SourceTree enclose c0001,
      upperSum (treeEntries tree) ≤ 15689637625231593 := by
    have hLeft : sourceLeft c0001 = c0002 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0001 = c0003 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (9781565324087613 : ℤ) + 5908072301143980 = 15689637625231593 by decide] using
      (split_upper (enclose := enclose) c0001 (by decide) 9781565324087613 5908072301143980
        (by rw [hLeft]; exact hNode0002)
        (by rw [hRight]; exact hNode0003))
  have hNode0004 : ∃ tree : SourceTree enclose c0004,
      upperSum (treeEntries tree) ≤ 11795059250834190 := by
    exact leaf_upper (enclose := enclose) c0004 11795059250834190 hRow0002
  have hNode0000 : ∃ tree : SourceTree enclose c0000,
      upperSum (treeEntries tree) ≤ 27484696876065783 := by
    have hLeft : sourceLeft c0000 = c0001 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0000 = c0004 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (15689637625231593 : ℤ) + 11795059250834190 = 27484696876065783 by decide] using
      (split_upper (enclose := enclose) c0000 (by decide) 15689637625231593 11795059250834190
        (by rw [hLeft]; exact hNode0001)
        (by rw [hRight]; exact hNode0004))
  exact hNode0000

#print axioms source_tree_upper

end ImbalancedChen.P2OriginalCompactForestSubtree0003
