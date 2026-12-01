import Lean

/-! Kernel-computable finite index partitioning. The semantic sort remains
Lean's standard mergeSort and is identified by the proved permutation. -/

namespace ImbalancedChen.P1OriginalFourthNumericCover

private theorem filterPartitionPerm (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p ++ xs.filter (fun x => !(p x))).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases h : p a with
    | false =>
      have hMove : (xs.filter p ++ a :: xs.filter (fun x => !(p x))).Perm
          (a :: (xs.filter p ++ xs.filter (fun x => !(p x)))) := List.perm_middle
      simpa [h] using hMove.trans (ih.cons a)
    | true =>
      simpa [h] using ih.cons a

def partitionPositions : Nat → Nat → List Nat → List Nat
  | 0, _, xs => xs
  | d + 1, lower, xs =>
    let mid := lower + 2 ^ d
    let p : Nat → Bool := fun i => decide (i < mid)
    partitionPositions d lower (xs.filter p) ++
      partitionPositions d mid (xs.filter (fun i => !(p i)))

theorem partitionPositions_perm (depth lower : Nat) (xs : List Nat) :
    (partitionPositions depth lower xs).Perm xs := by
  induction depth generalizing lower xs with
  | zero => exact .refl _
  | succ d ih =>
    let mid := lower + 2 ^ d
    let p : Nat → Bool := fun i => decide (i < mid)
    change (partitionPositions d lower (xs.filter p) ++
      partitionPositions d mid (xs.filter (fun i => !(p i)))).Perm xs
    exact ((ih lower (xs.filter p)).append (ih mid (xs.filter (fun i => !(p i))))).trans
      (filterPartitionPerm p xs)

theorem sortedRange_of_partition (depth start count : Nat) (positions : List Nat)
    (h : partitionPositions depth start positions = (List.range count).map (fun i => start + i)) :
    positions.mergeSort (fun a b => decide (a ≤ b)) = (List.range count).map (fun i => start + i) := by
  let cmp : Nat → Nat → Bool := fun a b => decide (a ≤ b)
  have htrans (a b c : Nat) : cmp a b → cmp b c → cmp a c := by
    intro hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htotal (a b : Nat) : cmp a b || cmp b a := by
    rcases Nat.le_total a b with hab | hba
    · simp [cmp, hab]
    · simp [cmp, hba]
  have hfirst : (positions.mergeSort cmp).Pairwise (fun a b => a ≤ b) :=
    (List.pairwise_mergeSort htrans htotal positions).imp (fun hab => of_decide_eq_true hab)
  have hsecond : ((List.range count).map (fun i => start + i)).Pairwise (fun a b => a ≤ b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ hij
    simp only [List.getElem_map, List.getElem_range]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ i) hij) start
  have hp : (positions.mergeSort cmp).Perm ((List.range count).map (fun i => start + i)) :=
    (List.mergeSort_perm positions cmp).trans
      ((partitionPositions_perm depth start positions).symm.trans (List.Perm.of_eq h))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂) hfirst hsecond hp

end ImbalancedChen.P1OriginalFourthNumericCover
