import ImbalancedChen.P5OriginalRestoreShape

/-! F073 full-bank certification. Every batch covers a consecutive
interval of the canonical sorted code archive, with its already
certified and new codes partitioned explicitly. Append combines
proofs, rather than recomputing or sorting enormous closed lists. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

set_option maxRecDepth 2000

def restoreRangeCheck (lo hi : ℕ) : List ℕ → Bool
  | [] => decide (lo ≤ hi)
  | c::cs => decide (lo < c) && validRestoreCode c && restoreRangeCheck c hi cs

private theorem rangeCheck_lower (lo mid hi : ℕ) (xs : List ℕ)
    (hm : lo ≤ mid) (h : restoreRangeCheck mid hi xs = true) :
    restoreRangeCheck lo hi xs = true := by
  cases xs with
  | nil =>
      simp only [restoreRangeCheck,decide_eq_true_eq] at h ⊢
      exact hm.trans h
  | cons x xs =>
      simp only [restoreRangeCheck,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
      exact ⟨⟨hm.trans_lt h.1.1,h.1.2⟩,h.2⟩

theorem restoreRangeCheck_append (a b c : ℕ) (xs ys : List ℕ)
    (hx : restoreRangeCheck a b xs = true) (hy : restoreRangeCheck b c ys = true) :
    restoreRangeCheck a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
      have hab : a ≤ b := of_decide_eq_true hx
      exact rangeCheck_lower a b c ys hab hy
  | cons x xs ih =>
      simp only [restoreRangeCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
      simp only [List.cons_append,restoreRangeCheck,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hx.1,ih x hx.2⟩

private theorem rangeCheck_parts (a b : ℕ) (xs : List ℕ)
    (h : restoreRangeCheck a b xs = true) :
    restoreCodesAbove a xs = true ∧ xs.all validRestoreCode = true := by
  induction xs generalizing a with
  | nil => simp [restoreCodesAbove]
  | cons x xs ih =>
      simp only [restoreRangeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨h₁,h₂⟩ := ih x h.2
      simp only [restoreCodesAbove,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨h.1.1,h₁⟩,h.1.2,h₂⟩

theorem restoreRangeCheck_sparse (b : ℕ) (xs : List ℕ)
    (h : restoreRangeCheck 0 b xs = true) : sparseRestoreCheck xs = true := by
  simpa only [sparseRestoreCheck,Bool.and_eq_true] using rangeCheck_parts 0 b xs h

/-- Check a sorted master list against the disjoint old/new projections.
Recursion is structural on the master list. No global sort or set
difference is evaluated in the kernel. -/
def restorePartitionCheck : List ℕ → List ℕ → List ℕ → Bool
  | [], old, new => old.isEmpty && new.isEmpty
  | _::_, [], [] => false
  | a::as, [], n::ns => decide (a = n) && restorePartitionCheck as [] ns
  | a::as, o::os, new =>
      if a = o then restorePartitionCheck as os new
      else match new with
        | [] => false
        | n::ns => decide (a = n) && restorePartitionCheck as (o::os) ns

private theorem sparseFloor_cons (n : ℕ) (xs : List ℕ) :
    sparseRestoreFloor (n::xs) = fastBoxFloor (decodeRestoreCode n) + sparseRestoreFloor xs := rfl

attribute [local irreducible] sparseRestoreFloor fastBoxFloor

theorem restorePartitionCheck_sum (all old new : List ℕ)
    (h : restorePartitionCheck all old new = true) :
    sparseRestoreFloor all = sparseRestoreFloor old + sparseRestoreFloor new := by
  induction all generalizing old new with
  | nil =>
      cases old <;> cases new <;> simp [restorePartitionCheck] at h
      unfold sparseRestoreFloor
      rfl
  | cons a as ih =>
      cases old with
      | nil =>
          cases new with
          | nil => simp [restorePartitionCheck] at h
          | cons n ns =>
              simp only [restorePartitionCheck,Bool.and_eq_true,decide_eq_true_eq] at h
              obtain ⟨rfl,ht⟩ := h
              have he := ih [] ns ht
              rw [sparseFloor_cons,sparseFloor_cons,he]
              omega
      | cons o os =>
          by_cases he : a = o
          · subst o
            simp only [restorePartitionCheck] at h
            rw [sparseFloor_cons a as, sparseFloor_cons a os, ih os new h]
            omega
          · cases new with
            | nil => simp [restorePartitionCheck,he] at h
            | cons n ns =>
                simp only [restorePartitionCheck,if_neg he,Bool.and_eq_true,decide_eq_true_eq] at h
                obtain ⟨rfl,ht⟩ := h
                rw [sparseFloor_cons a as, ih (o::os) ns ht, sparseFloor_cons a ns]
                omega

/-- The only assembly object for the full certificate: each interval
carries its canonical IDs, partition and certified new subtotal. -/
structure RestoreBatch (lo hi : ℕ) where
  codes : List ℕ
  oldCodes : List ℕ
  newCodes : List ℕ
  value : ℕ
  rangeOK : restoreRangeCheck lo hi codes = true
  partitionOK : sparseRestoreFloor codes =
    sparseRestoreFloor oldCodes + sparseRestoreFloor newCodes
  valueOK : value ≤ sparseRestoreFloor newCodes

def RestoreBatch.append {a b c : ℕ} (x : RestoreBatch a b) (y : RestoreBatch b c) :
    RestoreBatch a c where
  codes := x.codes ++ y.codes
  oldCodes := x.oldCodes ++ y.oldCodes
  newCodes := x.newCodes ++ y.newCodes
  value := x.value + y.value
  rangeOK := restoreRangeCheck_append _ _ _ _ _ x.rangeOK y.rangeOK
  partitionOK := by
    rw [sparseRestoreFloor_append,sparseRestoreFloor_append,sparseRestoreFloor_append,
      x.partitionOK,y.partitionOK]
    omega
  valueOK := by
    rw [sparseRestoreFloor_append]
    exact Nat.add_le_add x.valueOK y.valueOK

def makeRestoreBatch {a b : ℕ} (C : RestoreShapeCache) (hC : ShapeCacheSound C)
    (codes old : List ℕ) (rows : List (PreparedRestore × ℤ))
    (hr : restoreRangeCheck a b codes = true)
    (hp : restorePartitionCheck codes old (preparedCodes (scalarPreparedRows rows)) = true)
    (hc : rows.all (shapePreparedCheck C) = true) : RestoreBatch a b where
  codes := codes
  oldCodes := old
  newCodes := preparedCodes (scalarPreparedRows rows)
  value := preparedTotal (scalarPreparedRows rows)
  rangeOK := hr
  partitionOK := restorePartitionCheck_sum _ _ _ hp
  valueOK := shapePreparedTotal_le_sparse_of_sound C hC rows hc

theorem RestoreBatch.finish {b : ℕ} (x : RestoreBatch 0 b)
    (oldValue : ℕ) (hold : oldValue ≤ sparseRestoreFloor x.oldCodes) :
    oldValue + x.value ≤ sourceRestoreTotal := by
  calc
    _ ≤ sparseRestoreFloor x.oldCodes + sparseRestoreFloor x.newCodes :=
      Nat.add_le_add hold x.valueOK
    _ = sparseRestoreFloor x.codes := x.partitionOK.symm
    _ ≤ sourceRestoreTotal := sparseRestoreFloor_le _ (restoreRangeCheck_sparse _ _ x.rangeOK)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

