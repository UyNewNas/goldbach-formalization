import ImbalancedChen.P2OriginalCompactForestUpperAssembly
import ImbalancedChen.P2OriginalCompactQ80SmallRoots
import Mathlib.Tactic.FinCases

/-! Actual source root 7, left child: five terminal leaves 5593..5597.
Preorder bits [11180,11189). Reuses one finite numerical batch.
Candidate only; this theorem does not assert a full forest endpoint. -/
namespace ImbalancedChen.P2OriginalCompactForestRoot07Left

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly
open P2OriginalCompactForestUpperAssembly

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] enclose

theorem source_tree_upper :
    ∃ tree : SourceTree enclose ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07Left.rootCell,
      upperSum (treeEntries tree) ≤ ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07Left.candidateUpperSum := by
  let c0000 : RawBox := (![157286400000, 157286400000, 16106127360], ![159383552000, 159383552000, 24159191040])
  let c0001 : RawBox := (![157286400000, 157286400000, 16106127360], ![159383552000, 159383552000, 20132659200])
  let c0002 : RawBox := (![157286400000, 157286400000, 20132659200], ![159383552000, 159383552000, 24159191040])
  let c0003 : RawBox := (![157286400000, 157286400000, 20132659200], ![159383552000, 159383552000, 22145925120])
  let c0004 : RawBox := (![157286400000, 157286400000, 22145925120], ![159383552000, 159383552000, 24159191040])
  let c0005 : RawBox := (![157286400000, 157286400000, 22145925120], ![159383552000, 159383552000, 23152558080])
  let c0006 : RawBox := (![157286400000, 157286400000, 23152558080], ![159383552000, 159383552000, 24159191040])
  let c0007 : RawBox := (![157286400000, 157286400000, 23152558080], ![159383552000, 159383552000, 23655874560])
  let c0008 : RawBox := (![157286400000, 157286400000, 23655874560], ![159383552000, 159383552000, 24159191040])
  have hRows := ImbalancedChen.P2OriginalCompactQ80SmallRoots.Root07Left.source_upper_le
  simp only [ImbalancedChen.P2OriginalCompactQ80SmallRoots.Root07Left.rows, ImbalancedChen.P2OriginalCompactQ80SmallRootsData.Root07Left.rows, List.forall_mem_cons] at hRows
  rcases hRows with ⟨hRow0000, hRow0001, hRow0002, hRow0003, hRow0004, _⟩
  have hNode0001 : ∃ tree : SourceTree enclose c0001,
      upperSum (treeEntries tree) ≤ 3794610888739410 := by
    exact leaf_upper (enclose := enclose) c0001 3794610888739410 hRow0000
  have hNode0003 : ∃ tree : SourceTree enclose c0003,
      upperSum (treeEntries tree) ≤ 10063015759080603 := by
    exact leaf_upper (enclose := enclose) c0003 10063015759080603 hRow0001
  have hNode0005 : ∃ tree : SourceTree enclose c0005,
      upperSum (treeEntries tree) ≤ 8355375441285734 := by
    exact leaf_upper (enclose := enclose) c0005 8355375441285734 hRow0002
  have hNode0007 : ∃ tree : SourceTree enclose c0007,
      upperSum (treeEntries tree) ≤ 5169127808699425 := by
    exact leaf_upper (enclose := enclose) c0007 5169127808699425 hRow0003
  have hNode0008 : ∃ tree : SourceTree enclose c0008,
      upperSum (treeEntries tree) ≤ 7222258593338967 := by
    exact leaf_upper (enclose := enclose) c0008 7222258593338967 hRow0004
  have hNode0006 : ∃ tree : SourceTree enclose c0006,
      upperSum (treeEntries tree) ≤ 12391386402038392 := by
    have hLeft : sourceLeft c0006 = c0007 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0006 = c0008 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (5169127808699425 : ℤ) + 7222258593338967 = 12391386402038392 by decide] using
      (split_upper (enclose := enclose) c0006 (by decide) 5169127808699425 7222258593338967
        (by rw [hLeft]; exact hNode0007)
        (by rw [hRight]; exact hNode0008))
  have hNode0004 : ∃ tree : SourceTree enclose c0004,
      upperSum (treeEntries tree) ≤ 20746761843324126 := by
    have hLeft : sourceLeft c0004 = c0005 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0004 = c0006 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (8355375441285734 : ℤ) + 12391386402038392 = 20746761843324126 by decide] using
      (split_upper (enclose := enclose) c0004 (by decide) 8355375441285734 12391386402038392
        (by rw [hLeft]; exact hNode0005)
        (by rw [hRight]; exact hNode0006))
  have hNode0002 : ∃ tree : SourceTree enclose c0002,
      upperSum (treeEntries tree) ≤ 30809777602404729 := by
    have hLeft : sourceLeft c0002 = c0003 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0002 = c0004 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (10063015759080603 : ℤ) + 20746761843324126 = 30809777602404729 by decide] using
      (split_upper (enclose := enclose) c0002 (by decide) 10063015759080603 20746761843324126
        (by rw [hLeft]; exact hNode0003)
        (by rw [hRight]; exact hNode0004))
  have hNode0000 : ∃ tree : SourceTree enclose c0000,
      upperSum (treeEntries tree) ≤ 34604388491144139 := by
    have hLeft : sourceLeft c0000 = c0001 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    have hRight : sourceRight c0000 = c0002 := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    simpa only [show (3794610888739410 : ℤ) + 30809777602404729 = 34604388491144139 by decide] using
      (split_upper (enclose := enclose) c0000 (by decide) 3794610888739410 30809777602404729
        (by rw [hLeft]; exact hNode0001)
        (by rw [hRight]; exact hNode0002))
  exact hNode0000

#print axioms source_tree_upper

end ImbalancedChen.P2OriginalCompactForestRoot07Left
