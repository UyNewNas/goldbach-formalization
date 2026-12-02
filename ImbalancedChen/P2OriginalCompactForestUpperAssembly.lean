import ImbalancedChen.P2OriginalPriorityForestLedger

/-!
Finite upper-sum assembly for the existing source-indexed trees and forests.

These three implications compose already proved leaf or subtree upper bounds.
The source constructors retain the original axis, midpoint, and both children.
No new tree type, parser, numerical checker, run witness, or endpoint is defined.
The leaf serial is irrelevant to the complete upper sum and is set to zero.
-/
namespace ImbalancedChen.P2OriginalCompactForestUpperAssembly

open P4AOriginalInitialSeedInventorySourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPrioritySerialQueueSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly

variable {enclose : SeedCell → Bounds}

/-- A proved upper bound for the actual evaluator gives a one-leaf witness. -/
theorem leaf_upper (c : SeedCell) (u : ℤ)
    (hUpper : (enclose c).upper ≤ u) :
    ∃ tree : SourceTree enclose c, upperSum (treeEntries tree) ≤ u := by
  refine ⟨.leaf c 0, ?_⟩
  simpa only [treeEntries, upperSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using hUpper

/-- Compose the two actual source children without unfolding their witnesses. -/
theorem split_upper (c : SeedCell)
    (width : c.1 (originalAxis c) + 2 ≤ c.2 (originalAxis c))
    (uLeft uRight : ℤ)
    (hLeft : ∃ tree : SourceTree enclose (sourceLeft c),
      upperSum (treeEntries tree) ≤ uLeft)
    (hRight : ∃ tree : SourceTree enclose (sourceRight c),
      upperSum (treeEntries tree) ≤ uRight) :
    ∃ tree : SourceTree enclose c,
      upperSum (treeEntries tree) ≤ uLeft + uRight := by
  rcases hLeft with ⟨left, hLeft⟩
  rcases hRight with ⟨right, hRight⟩
  refine ⟨.split c width left right, ?_⟩
  change upperSum (treeEntries left ++ treeEntries right) ≤ uLeft + uRight
  rw [upperSum_append]
  exact add_le_add hLeft hRight

/-- Prepend a proved source-root tree to a proved source forest. -/
theorem cons_upper (c : SeedCell) (cs : List SeedCell)
    (uTree uRest : ℤ)
    (hTree : ∃ tree : SourceTree enclose c,
      upperSum (treeEntries tree) ≤ uTree)
    (hRest : ∃ forest : SourceForest enclose cs,
      upperSum (entries forest) ≤ uRest) :
    ∃ forest : SourceForest enclose (c :: cs),
      upperSum (entries forest) ≤ uTree + uRest := by
  rcases hTree with ⟨tree, hTree⟩
  rcases hRest with ⟨rest, hRest⟩
  refine ⟨.cons tree rest, ?_⟩
  change upperSum (treeEntries tree ++ entries rest) ≤ uTree + uRest
  rw [upperSum_append]
  exact add_le_add hTree hRest

#print axioms leaf_upper
#print axioms split_upper
#print axioms cons_upper

end ImbalancedChen.P2OriginalCompactForestUpperAssembly
