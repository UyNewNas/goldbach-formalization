import ImbalancedChen.P1OriginalFourthGuillotineBlocks

/-! The original archive is partitioned into consecutive ranges of
first-coordinate root cubes. This certificate composes the ranges in
archive order and uses only the first coordinate to separate strips. -/

namespace ImbalancedChen.P1OriginalFourthStripPartition

open P1OriginalFourthPackedTable
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthManifestSegments
open P1OriginalFourthGuillotineBlocks

/-- Containment in the original first-coordinate root strip. -/
def inStrip (root : ℕ) (r : FourthWireRow) : Prop :=
  r.lo 0 / 1024 = root ∧ r.hi 0 ≤ 1024 * (root + 1)

instance (root : ℕ) (r : FourthWireRow) : Decidable (inStrip root r) := by
  unfold inStrip
  infer_instance

theorem different_strips_separate (a b : ℕ) (x y : FourthWireRow)
    (hx : inStrip a x) (hy : inStrip b y) (h : a ≠ b) : Sep x y := by
  have hxLo := Nat.div_mul_le_self (x.lo 0) 1024
  have hyLo := Nat.div_mul_le_self (y.lo 0) 1024
  rw [hx.1] at hxLo
  rw [hy.1] at hyLo
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact cut_separates 0 x y (by have h := hx.2; omega)
  · exact (cut_separates 0 y x (by have h := hy.2; omega)).symm

/-- A strip certificate belongs to the precise archived occurrence range.
The local disjointness proof can come from midpoint or indexed root checks. -/
def stripCertificate (root start count : ℕ) : Prop :=
  let rows := (originalFourthWireRows.drop start).take count
  rows.length = count ∧ (∀ r ∈ rows, inStrip root r) ∧ rows.Pairwise Sep

noncomputable def stripCheck (root start count : ℕ) : Bool :=
  match decodeWireRows (archiveBlockBytes start count) with
  | none => false
  | some rows =>
      decide (rows.length = count) &&
        (rows.all (fun r => decide (inStrip root r)) &&
          check 58 (fun i => if i = 0 then 1024 * root else 0)
            (fun i => if i = 0 then 1024 * (root + 1) else 65536) rows)

theorem stripCheck_sound (root start count : ℕ) (h : stripCheck root start count = true) :
    stripCertificate root start count := by
  rw [stripCheck, decode_archiveBlock] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun r hr => of_decide_eq_true (List.all_eq_true.mp h.2.1 r hr), check_sound 58 _ _ _ h.2.2⟩

/-- Each entry is a first-coordinate root ID and its row count, and the
next strip starts at exactly the previous strip's ending position. -/
def consecutiveCertificates : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (root,count) :: tail =>
      stripCertificate root start count ∧ consecutiveCertificates (start + count) tail

private theorem slice_append {α : Type} (rows : List α) (start n m : ℕ) :
    (rows.drop start).take (n + m) =
      (rows.drop start).take n ++ (rows.drop (start + n)).take m := by
  have takeSplit (xs : List α) (k l : ℕ) :
      xs.take (k+l) = xs.take k ++ (xs.drop k).take l := by
    induction k generalizing xs with
    | zero => simp
    | succ k ih =>
      cases xs with
      | nil => simp
      | cons x xs => simp [Nat.succ_add, ih]
  simpa only [List.drop_drop, Nat.add_comm start n] using takeSplit (rows.drop start) n m

theorem consecutiveCertificates_sound (start : ℕ) (strips : List (ℕ × ℕ))
    (hIDs : strips.Pairwise (fun a b => a.1 ≠ b.1))
    (hChecks : consecutiveCertificates start strips) :
    let rows := (originalFourthWireRows.drop start).take (strips.map Prod.snd).sum
    (∀ r ∈ rows, ∃ p ∈ strips, inStrip p.1 r) ∧ rows.Pairwise Sep := by
  induction strips generalizing start with
  | nil => simp
  | cons p strips ih =>
    rcases p with ⟨a,k⟩
    obtain ⟨hNew, hRest⟩ := hChecks
    obtain ⟨hDistinct, hTail⟩ := List.pairwise_cons.mp hIDs
    obtain ⟨hCover, hPair⟩ := ih (start + k) hTail hRest
    simp only [List.map_cons, List.sum_cons, slice_append]
    refine ⟨?_, List.pairwise_append.mpr ⟨hNew.2.2, hPair, ?_⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact ⟨(a,k), List.mem_cons_self, hNew.2.1 r h⟩
      · obtain ⟨q, hq, hRoot⟩ := hCover r h
        exact ⟨q, List.mem_cons_of_mem _ hq, hRoot⟩
    · intro x hx y hy
      obtain ⟨q, hq, hY⟩ := hCover y hy
      exact different_strips_separate a q.1 x y (hNew.2.1 x hx) hY (hDistinct q hq)

/-- A complete count cover instantiates the result on the original wire
list without a separate permutation of occurrences between strips. -/
theorem archive_halfOpen_disjoint_of_strips (strips : List (ℕ × ℕ))
    (hIDs : strips.Pairwise (fun a b => a.1 ≠ b.1))
    (hChecks : consecutiveCertificates 0 strips)
    (hTotal : (strips.map Prod.snd).sum = originalFourthWireRows.length) :
    originalFourthWireRows.Pairwise Sep := by
  have h := (consecutiveCertificates_sound 0 strips hIDs hChecks).2
  simpa only [hTotal, List.drop_zero, List.take_of_length_le (le_refl _)] using h

private theorem strip14Check : stripCheck 14 0 138 = true := by decide
private theorem strip15Check : stripCheck 15 138 368 = true := by decide

/-- Both exact archive ranges have their original lengths and root IDs. -/
theorem firstTwoStripCertificates : consecutiveCertificates 0 [(14,138),(15,368)] :=
  ⟨stripCheck_sound 14 0 138 strip14Check,
    stripCheck_sound 15 138 368 strip15Check, trivial⟩

theorem first506_halfOpen_disjoint : (originalFourthWireRows.take 506).Pairwise Sep := by
  have hIDs : [(14,138),(15,368)].Pairwise
      (fun (a b : ℕ × ℕ) => a.1 ≠ b.1) := by decide
  have h := (consecutiveCertificates_sound 0 [(14,138),(15,368)] hIDs
    firstTwoStripCertificates).2
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_zero,
    show 138 + (368 + 0) = (506 : ℕ) by decide] using h

end ImbalancedChen.P1OriginalFourthStripPartition
