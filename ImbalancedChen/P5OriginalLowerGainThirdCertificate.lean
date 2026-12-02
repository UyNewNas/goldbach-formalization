import ImbalancedChen.P5OriginalLowerGainThirdGrid
import Mathlib.Data.List.Sort

/-! A finite certificate for the original second-start third gain. Groups
carry the original 900-mesh box, and every entry carries a Q160 floor. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate

open Set OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open scoped BigOperators

structure Entry where
  row : LowerGainThreeRow
  credit : ℤ

structure Group where
  bin : ℕ × ℕ
  rows : List Entry

def Group.key (g : Group) : ℕ := g.bin.1 * 900 + g.bin.2

def Group.numerator (g : Group) : ℤ := (g.rows.map Entry.credit).sum

def numerator (groups : List Group) : ℤ := (groups.map Group.numerator).sum

private instance (d : LowerGainThreeRow) (bin : ℕ × ℕ) : Decidable (d.InHistoryCell 900 bin) := by
  unfold LowerGainThreeRow.InHistoryCell
  infer_instance

private instance (d e : LowerGainThreeRow) : Decidable (d.Separate e) := by
  unfold LowerGainThreeRow.Separate
  infer_instance

/-- The arithmetic and geometry checks for one original history grid box. -/
def Group.check (g : Group) (read : ℕ → OriginalNode) (limit : ℕ) : Bool :=
  (g.rows.all fun e => decide (e.row.InHistoryCell 900 g.bin) &&
    e.row.geometryCheck (19 / 125) && decide (e.row.readThrough ≤ limit) &&
    e.row.creditCheck read e.credit) &&
  decide (g.rows.Pairwise fun e f => e.row.Separate f.row)

private theorem Group.rowFacts {g : Group} {read : ℕ → OriginalNode} {limit : ℕ}
    (hg : g.check read limit = true) {e : Entry} (he : e ∈ g.rows) :
    e.row.InHistoryCell 900 g.bin ∧ e.row.geometryCheck (19 / 125) = true ∧
      e.row.readThrough ≤ limit ∧ e.row.creditCheck read e.credit = true := by
  simp only [Group.check, Bool.and_eq_true] at hg
  have h := List.all_eq_true.mp hg.1 e he
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

private theorem Group.separate {g : Group} {read : ℕ → OriginalNode} {limit : ℕ}
    (hg : g.check read limit = true) {i j : Fin g.rows.length} (hij : i ≠ j) :
    (g.rows.get i).row.Separate (g.rows.get j).row := by
  simp only [Group.check, Bool.and_eq_true] at hg
  have h : g.rows.Pairwise (fun e f => e.row.Separate f.row) := of_decide_eq_true hg.2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.rel_get_of_lt hlt
  · have hr := h.rel_get_of_lt hlt
    unfold LowerGainThreeRow.Separate at hr ⊢
    tauto

private theorem bin_injective {groups : List Group} (hs : (groups.map Group.key).SortedLT) :
    Function.Injective (fun i : Fin groups.length => (groups.get i).bin) := by
  intro i j he
  have hi : i.val < (groups.map Group.key).length := by simp
  have hj : j.val < (groups.map Group.key).length := by simp
  have hk : (groups.map Group.key)[i.val]'hi = (groups.map Group.key)[j.val]'hj := by
    simpa only [List.getElem_map, List.get_eq_getElem, Group.key] using
      congrArg (fun p : ℕ × ℕ => p.1 * 900 + p.2) he
  exact Fin.ext (hs.nodup.getElem_inj_iff.mp hk)

private theorem sum_get {α : Type*} (xs : List α) (f : α → ℤ) :
    ∑ i : Fin xs.length, f (xs.get i) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- Sum the actually checked entries against the original integral. The
input reader must agree with the original recurrence on its checked range. -/
theorem lower_bound (S : CompactStart) (hstart : S.start = .second)
    (groups : List Group) (read : ℕ → OriginalNode) (limit : ℕ)
    (hread : ∀ i ≤ limit, read i = originalFinalNodes i)
    (hkeys : (groups.map Group.key).SortedLT)
    (hcheck : ∀ g ∈ groups, g.check read limit = true) :
    (numerator groups : ℝ) / 2 ^ 160 ≤ lowerGainFullThreeIntegral S := by
  let Ix := Σ i : Fin groups.length, Fin (groups.get i).rows.length
  let entry (i : Ix) : Entry := (groups.get i.1).rows.get i.2
  let row (i : Ix) := (entry i).row
  let credit (i : Ix) := (entry i).credit
  let bin (i : Ix) := (groups.get i.1).bin
  have hgrp (i : Fin groups.length) : (groups.get i).check read limit = true :=
    hcheck _ (List.get_mem _ _)
  have hf (i : Ix) := (Group.rowFacts (hgrp i.1) (List.get_mem (groups.get i.1).rows i.2))
  have hbin (i : Ix) : (row i).InHistoryCell 900 (bin i) := (hf i).1
  have hgeometry (i : Ix) : (row i).geometryCheck (startCutoff S.start) = true := by
    simpa only [hstart, startCutoff] using (hf i).2.1
  have hlimit (i : Ix) : (row i).readThrough ≤ limit := (hf i).2.2.1
  have hcredit (i : Ix) : (row i).creditCheck read (credit i) = true := (hf i).2.2.2
  have hsep : (↑(Finset.univ : Finset Ix) : Set Ix).Pairwise
      (fun i j => bin i = bin j → (row i).Separate (row j)) := by
    intro i _ j _ hij hbinij
    obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    have he : a = b := bin_injective hkeys hbinij
    subst b
    have hne : u ≠ v := fun h => hij (by subst v; rfl)
    exact Group.separate (hgrp a) hne
  have h := LowerGainThreeRow.sum_checked_credit_le_on_history_grid S Finset.univ row credit read
    900 (by decide) bin (fun i _ => hbin i) (fun i _ => hgeometry i)
    (fun i _ j hj => hread j (hj.trans (hlimit i))) (fun i _ => hcredit i) hsep
  have hsum : ∑ i : Ix, credit i = numerator groups := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i : Fin groups.length, (groups.get i).numerator := by
        apply Finset.sum_congr rfl
        intro i _
        exact sum_get (groups.get i).rows Entry.credit
      _ = _ := sum_get groups Group.numerator
  rwa [← Finset.sum_div, ← Int.cast_sum, hsum] at h

/-- Each page records its checks and integer subtotal separately, so the
final sum can reuse their proofs without reducing the Q112 queries again. -/
structure Page (read : ℕ → OriginalNode) (limit : ℕ) where
  groups : List Group
  checked : (groups.all fun g => g.check read limit) = true
  subtotal : ℤ
  subtotal_eq : numerator groups = subtotal

private theorem numerator_append (a b : List Group) :
    numerator (a ++ b) = numerator a + numerator b := by
  simp [numerator]

private theorem numerator_pages {read : ℕ → OriginalNode} {limit : ℕ}
    (pages : List (Page read limit)) :
    numerator (pages.map Page.groups).flatten = (pages.map Page.subtotal).sum := by
  induction pages with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, numerator_append, p.subtotal_eq, ih]

theorem lower_bound_of_pages (S : CompactStart) (hstart : S.start = .second)
    {read : ℕ → OriginalNode} {limit : ℕ} (hread : ∀ i ≤ limit, read i = originalFinalNodes i)
    (pages : List (Page read limit))
    (hkeys : ((pages.map Page.groups).flatten.map Group.key).SortedLT) :
    ((pages.map Page.subtotal).sum : ℝ) / 2 ^ 160 ≤ lowerGainFullThreeIntegral S := by
  rw [← numerator_pages]
  apply lower_bound S hstart _ read limit hread hkeys
  intro g hg
  obtain ⟨groups, hgroups, hmem⟩ := List.mem_flatten.mp hg
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hgroups
  exact List.all_eq_true.mp p.checked g (hp.symm ▸ hmem)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate
