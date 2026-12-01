import ImbalancedChen.P1OriginalFourthGuillotineBlocks

/-! The archived midpoint verifier groups the original integer rows into
root cubes of side 1024. Within a root it checks midpoint separation.
Across roots, a differing coordinate separates the physical half-open
boxes. The archive result also checks that the groups carry every
original occurrence, even if their order changes. -/

namespace ImbalancedChen.P1OriginalFourthRootPartition

open P1OriginalFourthPackedTable
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks

/-- Root indices of the side-1024 cubes in the original verifier. -/
def rootId (r : FourthWireRow) : Endpoints := fun i => r.lo i / 1024

/-- The upper endpoint bound using the lower endpoint's root. -/
def inRoot (a : Endpoints) (r : FourthWireRow) : Prop :=
  ∀ i, rootId r i = a i ∧ r.hi i ≤ 1024 * (a i + 1)

instance (a : Endpoints) (r : FourthWireRow) : Decidable (inRoot a r) := by
  unfold inRoot
  infer_instance

theorem different_roots_separate (a b : Endpoints) (x y : FourthWireRow)
    (hx : inRoot a x) (hy : inRoot b y) (hd : a ≠ b) : Sep x y := by
  classical
  obtain ⟨i, hne⟩ : ∃ i, a i ≠ b i := by
    by_contra! heq
    exact hd (funext heq)
  have hxLo := Nat.div_mul_le_self (x.lo i) 1024
  have hyLo := Nat.div_mul_le_self (y.lo i) 1024
  change rootId x i * 1024 ≤ x.lo i at hxLo
  change rootId y i * 1024 ≤ y.lo i at hyLo
  rw [(hx i).1] at hxLo
  rw [(hy i).1] at hyLo
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact cut_separates i x y (by have h := (hx i).2; omega)
  · exact (cut_separates i y x (by have h := (hy i).2; omega)).symm

/-- A root check uses the original 1024-unit cube in every coordinate.
At most ten halvings in each of four coordinates occur within a root. -/
def rootCheck (a : Endpoints) (rows : List FourthWireRow) : Bool :=
  rows.all (fun r => decide (inRoot a r)) &&
    check 40 (fun i => 1024 * a i) (fun i => 1024 * (a i + 1)) rows

theorem rootPartition_halfOpen_disjoint (roots : List (Endpoints × List FourthWireRow))
    (hIDs : roots.Pairwise (fun a b => a.1 ≠ b.1))
    (hChecks : ∀ p ∈ roots, rootCheck p.1 p.2 = true) :
    (roots.flatMap Prod.snd).Pairwise Sep := by
  induction roots with
  | nil => simp
  | cons a roots ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      have hIDs' := List.pairwise_cons.mp hIDs
      have ha := hChecks a List.mem_cons_self
      simp only [rootCheck, Bool.and_eq_true] at ha
      refine ⟨check_sound 40 _ _ _ ha.2,
        ih hIDs'.2 (fun b hb => hChecks b (List.mem_cons_of_mem _ hb)), ?_⟩
      intro x hx y hy
      obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      have hc := hChecks b (List.mem_cons_of_mem _ hb)
      simp only [rootCheck, Bool.and_eq_true] at hc
      exact different_roots_separate a.1 b.1 x y
        (of_decide_eq_true (List.all_eq_true.mp ha.1 x hx))
        (of_decide_eq_true (List.all_eq_true.mp hc.1 y hy))
        (hIDs'.1 b hb)

/-- A checked lookup in each direction verifies the original-to-grouped
coverage by index. The binding ties every grouped occurrence to its exact
wire row, so repeated row values do not lose positions. -/
theorem archive_halfOpen_disjoint_of_rootIndexCover
    (roots : List (Endpoints × List FourthWireRow))
    (hIDs : roots.Pairwise (fun a b => a.1 ≠ b.1))
    (hChecks : ∀ p ∈ roots, rootCheck p.1 p.2 = true)
    (hLength : (roots.flatMap Prod.snd).length = originalFourthWireRows.length)
    (order inverse : Fin originalFourthWireRows.length → Fin originalFourthWireRows.length)
    (hInverse : ∀ i, order (inverse i) = i)
    (hBinding : ∀ i : Fin originalFourthWireRows.length,
      (roots.flatMap Prod.snd)[i.val]'(hLength.symm ▸ i.isLt) =
        originalFourthWireRows[(order i).val]) :
    originalFourthWireRows.Pairwise Sep := by
  have grouped := List.pairwise_iff_getElem.mp (rootPartition_halfOpen_disjoint roots hIDs hChecks)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  let left : Fin originalFourthWireRows.length := inverse ⟨i, hi⟩
  let right : Fin originalFourthWireRows.length := inverse ⟨j, hj⟩
  have hleft : order left = ⟨i, hi⟩ := hInverse _
  have hright : order right = ⟨j, hj⟩ := hInverse _
  have hne : left.val ≠ right.val := by
    intro he
    have h := congrArg order (Fin.ext he)
    rw [hleft, hright] at h
    exact hij.ne (congrArg Fin.val h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := grouped left.val right.val (hLength.symm ▸ left.isLt)
      (hLength.symm ▸ right.isLt) hlt
    rw [hBinding left, hBinding right] at h
    simpa only [hleft, hright] using h
  · have h := grouped right.val left.val (hLength.symm ▸ right.isLt)
      (hLength.symm ▸ left.isLt) hgt
    rw [hBinding right, hBinding left] at h
    have hs : Sep originalFourthWireRows[(order left).val]
        originalFourthWireRows[(order right).val] := h.symm
    simpa only [hleft, hright] using hs

private theorem prefixCheck : archiveDisjointCheck 0 512 = true := by decide

/-- Pairwise disjointness of the first 512 original archived physical boxes. -/
theorem prefix512_halfOpen_disjoint :
    (originalFourthWireRows.take 512).Pairwise Sep := by
  simpa only [List.drop_zero] using archiveBlock_halfOpen_disjoint 0 512 prefixCheck

end ImbalancedChen.P1OriginalFourthRootPartition
