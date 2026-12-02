import ImbalancedChen.P2OriginalCompactForestRoot07Left
import ImbalancedChen.P2OriginalCompactForestSubtree0128

/-! Complete original root 7. The right 128-leaf subtree is reused once.
The one parent split has the original axis, midpoint, and both exact children.
This is one complete initial-root witness, not the 21-root compact endpoint. -/
namespace ImbalancedChen.P2OriginalCompactForestRoot07

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly
open P2OriginalCompactForestUpperAssembly

attribute [local irreducible] enclose

theorem source_tree_upper :
    ∃ tree : SourceTree enclose ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07.rootCell,
      upperSum (treeEntries tree) ≤ ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07.candidateUpperSum := by
  let c := ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07.rootCell
  have hLeft : sourceLeft c = ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07Left.rootCell := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hRight : sourceRight c =
      P2OriginalCompactQ80LeafUpperBenchmark0128Data.rootCell := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hL : ∃ tree : SourceTree enclose (sourceLeft c),
      upperSum (treeEntries tree) ≤ 34604388491144139 := by
    rw [hLeft]
    exact P2OriginalCompactForestRoot07Left.source_tree_upper
  have hR : ∃ tree : SourceTree enclose (sourceRight c),
      upperSum (treeEntries tree) ≤ 1222600055494654616 := by
    rw [hRight]
    exact P2OriginalCompactForestSubtree0128.source_tree_upper
  have h := split_upper (enclose := enclose) c (by decide)
    34604388491144139 1222600055494654616 hL hR
  unfold ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07.candidateUpperSum
  simpa only [show (34604388491144139 : ℤ) + 1222600055494654616 =
    1257204443985798755 by decide] using h

#print axioms source_tree_upper
end ImbalancedChen.P2OriginalCompactForestRoot07
