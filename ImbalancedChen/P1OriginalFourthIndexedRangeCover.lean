import ImbalancedChen.P1OriginalFourthIndexedRootBatches

/-! A complete range cover checks only numeric position indices for the
global reconciliation. Each geometric batch is checked independently
through the original indexed archive reader. -/

namespace ImbalancedChen.P1OriginalFourthIndexedRangeCover

open P1OriginalFourthPackedTable
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthIndexedRootBatches

theorem flattenBatches_checked (start count : ℕ) (batches : List (List RootIndices))
    (hChecks : ∀ b ∈ batches, batchCheck start count b = true) :
    batchCheck start count batches.flatten = true := by
  induction batches with
  | nil => rfl
  | cons b batches ih =>
      exact batchCheck_append start count b batches.flatten
        (hChecks b List.mem_cons_self)
        (ih fun r hr => hChecks r (List.mem_cons_of_mem _ hr))

/-- Sorting is applied only to the position indices, never to the row data.
Equality to the exact consecutive range preserves multiplicity. -/
def sortedCover (start count : ℕ) (entries : List RootIndices) : Prop :=
  (entries.flatMap Prod.snd).mergeSort (fun a b => decide (a ≤ b)) =
    (List.range count).map (fun i => start + i)

instance (start count : ℕ) (entries : List RootIndices) :
    Decidable (sortedCover start count entries) := by
  unfold sortedCover
  infer_instance

private noncomputable def resolvedRow (i : ℕ) : FourthWireRow :=
  (readIndexedRow i).getD ⟨fun _ => 0, fun _ => 0, 0⟩

private theorem selectedRows_eq (entries : List RootIndices) :
    (entries.map rootRows).flatMap Prod.snd = (entries.flatMap Prod.snd).map resolvedRow := by
  induction entries with
  | nil => rfl
  | cons g entries ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
      rfl

private theorem consecutiveRows_eq (start count : ℕ)
    (hRange : start + count ≤ originalFourthWireRows.length) :
    (List.range count).map (fun i => resolvedRow (start+i)) =
      (originalFourthWireRows.drop start).take count := by
  have hsize : ((originalFourthWireRows.drop start).take count).length = count := by
    simp only [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_range] using hsize.symm
  · intro i hi _
    have hi' : i < count := by simpa only [List.length_map, List.length_range] using hi
    have hidx : start + i < originalFourthWireRows.length := by omega
    simp only [List.getElem_map, List.getElem_range, resolvedRow, readIndexedRow_eq,
      List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_take, List.getElem_drop]

private theorem pairwise_of_perm {xs ys : List FourthWireRow} (p : xs.Perm ys) :
    xs.Pairwise Sep → ys.Pairwise Sep := by
  induction p with
  | nil => intro h; exact h
  | cons a p ih =>
    intro h
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun b hb => hfirst b (p.mem_iff.mpr hb), ih htail⟩
  | swap _ _ _ =>
    intro h
    obtain ⟨hfirst, hinner⟩ := List.pairwise_cons.mp h
    obtain ⟨hsecond, htail⟩ := List.pairwise_cons.mp hinner
    refine List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨fun b hb => hfirst b (List.mem_cons_of_mem _ hb), htail⟩⟩
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst b
      exact (hfirst _ List.mem_cons_self).symm
    · exact hsecond b hb
  | trans _ _ ih₁ ih₂ =>
    intro h
    exact ih₂ (ih₁ h)

/-- The source is the exact archived range, in its original order. All
its occurrences are covered by independently checked root groups. -/
theorem archiveRange_halfOpen_disjoint (start count : ℕ) (entries : List RootIndices)
    (hRange : start + count ≤ originalFourthWireRows.length)
    (hChecks : batchCheck start count entries = true)
    (hIDs : entries.Pairwise (fun a b => a.1 ≠ b.1))
    (hCover : sortedCover start count entries) :
    ((originalFourthWireRows.drop start).take count).Pairwise Sep := by
  have hp := (List.mergeSort_perm (entries.flatMap Prod.snd) (fun a b => decide (a ≤ b))).symm
  rw [show (entries.flatMap Prod.snd).mergeSort (fun a b => decide (a ≤ b)) =
    (List.range count).map (fun i => start + i) from hCover] at hp
  have hs := hp.map resolvedRow
  simp only [List.map_map, Function.comp_def, consecutiveRows_eq start count hRange] at hs
  rw [← selectedRows_eq] at hs
  exact pairwise_of_perm hs (batch_halfOpen_disjoint start count entries hChecks hIDs)

end ImbalancedChen.P1OriginalFourthIndexedRangeCover
