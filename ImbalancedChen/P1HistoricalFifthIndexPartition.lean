import ImbalancedChen.P1HistoricalFifthIndexBridge

/-!
P1.4 indexed source partition extracted from the original source-only owner
module. This proves an exact partition of finite source indices; it does NOT
prove that all indices are licensed, that original Full87 owner choices are
valid, or that the real signed gain is positive.
-/

namespace ImbalancedChen.P1HistoricalFifthIndexPartition

noncomputable section
open scoped Classical

open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

/-- The finite positional index type comes from the compiled source bridge. -/
abbrev ArchiveIndex := ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex

/-- Reuse the original typed row without converting the archive to a finset. -/
abbrev archiveRow := ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow

def baseGeometry (raw : FifthWireRow) : Prop :=
  raw.grid = 400 ∧ 0 ≤ raw.mask ∧ (∀ k, 1 ≤ raw.lo k) ∧ raw.lo 0 ≤ 77

def licensedIndices : Finset ArchiveIndex :=
  Finset.univ.filter (fun i => baseGeometry (archiveRow i))

def residualIndices : Finset ArchiveIndex :=
  Finset.univ \ licensedIndices

theorem licensedIndex_geometry (i : ArchiveIndex) (hi : i ∈ licensedIndices) :
    baseGeometry (archiveRow i) :=
  (Finset.mem_filter.mp hi).2

theorem residualIndex_iff (i : ArchiveIndex) :
    i ∈ residualIndices ↔ ¬ baseGeometry (archiveRow i) := by
  simp only [residualIndices, Finset.mem_sdiff, Finset.mem_univ, licensedIndices,
    Finset.mem_filter, true_and]

theorem full_source_index_partition :
    licensedIndices ∪ residualIndices = Finset.univ := by
  ext i
  simp only [Finset.mem_union, residualIndices, Finset.mem_sdiff,
    Finset.mem_univ, true_and, iff_true]
  by_cases hi : i ∈ licensedIndices
  · exact Or.inl hi
  · exact Or.inr hi

theorem source_index_partition_disjoint :
    Disjoint licensedIndices residualIndices := by
  apply Finset.disjoint_left.mpr
  intro i hi hir
  exact (Finset.mem_sdiff.mp hir).2 hi

end
end ImbalancedChen.P1HistoricalFifthIndexPartition

