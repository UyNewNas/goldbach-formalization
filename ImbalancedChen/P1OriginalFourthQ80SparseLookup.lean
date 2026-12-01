import ImbalancedChen.P1OriginalFourthRowQ80Integer

/-!
Certify the derivative values selected by a batch in a single scan of the
original table. The inner four floors use only those already checked values.
-/
namespace ImbalancedChen.P1OriginalFourthQ80SparseLookup

open scoped BigOperators
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthN8193 (stored)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1OriginalFourthRowQ80Integer (rowUnitsInt rowMeshIndex floorNumerator)

def checkSparse (offset : ℕ) (table : List ℕ) (requests : List (ℕ × ℕ)) : Bool :=
  match table, requests with
  | _, [] => true
  | [], _ :: _ => false
  | v :: rest, q :: qs =>
      if offset = q.1 then
        decide (v = q.2) && checkSparse (offset + 1) rest qs
      else checkSparse (offset + 1) rest (q :: qs)
termination_by structural table

def sparseLookup : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | q :: qs, j => if j = q.1 then q.2 else sparseLookup qs j

private theorem getD_cons_succ_zero (x : ℕ) (xs : List ℕ) (n : ℕ) :
    (x :: xs).getD (n + 1) 0 = xs.getD n 0 := rfl

private theorem cons_step (x : ℕ) (xs : List ℕ) (offset : ℕ) (p : ℕ × ℕ)
    (h : offset + 1 ≤ p.1 ∧ xs.getD (p.1 - (offset + 1)) 0 = p.2) :
    offset ≤ p.1 ∧ (x :: xs).getD (p.1 - offset) 0 = p.2 := by
  refine ⟨by omega, ?_⟩
  rw [show p.1 - offset = (p.1 - (offset + 1)) + 1 by omega, getD_cons_succ_zero]
  exact h.2

theorem checkSparse_sound (offset : ℕ) (table : List ℕ) (requests : List (ℕ × ℕ))
    (hc : checkSparse offset table requests = true) (p : ℕ × ℕ) (hp : p ∈ requests) :
    offset ≤ p.1 ∧ table.getD (p.1 - offset) 0 = p.2 := by
  induction table generalizing offset requests with
  | nil =>
      cases requests with
      | nil => simp at hp
      | cons q qs => simp [checkSparse] at hc
  | cons x xs ih =>
      cases requests with
      | nil => simp at hp
      | cons q qs =>
          by_cases hq : offset = q.1
          · simp only [checkSparse, if_pos hq, Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases List.mem_cons.mp hp with he | ht
            · subst p
              refine ⟨hq.le, ?_⟩
              rw [← hq, Nat.sub_self]
              exact hc.1
            · exact cons_step x xs offset p (ih (offset + 1) qs hc.2 ht)
          · have hc' : checkSparse (offset + 1) xs (q :: qs) = true := by
              simpa only [checkSparse, if_neg hq] using hc
            exact cons_step x xs offset p (ih (offset + 1) (q :: qs) hc' hp)

private theorem sparseLookup_eq (requests : List (ℕ × ℕ)) (lookup : ℕ → ℕ) (j : ℕ)
    (hv : ∀ p ∈ requests, lookup p.1 = p.2)
    (hj : j ∈ requests.map Prod.fst) : sparseLookup requests j = lookup j := by
  induction requests with
  | nil => simp at hj
  | cons q qs ih =>
      by_cases h : j = q.1
      · rw [sparseLookup, if_pos h, h]
        exact (hv q List.mem_cons_self).symm
      · simp only [List.map_cons, List.mem_cons, h, false_or] at hj
        rw [sparseLookup, if_neg h]
        exact ih (fun p hp => hv p (List.mem_cons_of_mem q hp)) hj

theorem sparseStored_eq (requests : List (ℕ × ℕ))
    (hc : checkSparse 0 derivativeLowerUnits requests = true)
    (j : ℕ) (hj : j ∈ requests.map Prod.fst) :
    sparseLookup requests j = stored j := by
  apply sparseLookup_eq requests stored j _ hj
  intro p hp
  simpa only [stored, Nat.sub_zero] using
    (checkSparse_sound 0 derivativeLowerUnits requests hc p hp).2

/-- A checked sparse derivative table gives the original four-floor total
whenever it contains all four exact mesh indices of the row. -/
theorem rowUnitsInt_sparse_eq (requests : List (ℕ × ℕ))
    (hc : checkSparse 0 derivativeLowerUnits requests = true)
    (r : FourthWireRow)
    (hindices : ∀ k : Fin 4, rowMeshIndex r k ∈ requests.map Prod.fst) :
    rowUnitsInt (sparseLookup requests) r = rowUnitsInt stored r := by
  unfold rowUnitsInt
  apply Finset.sum_congr rfl
  intro k _
  unfold floorNumerator
  rw [sparseStored_eq requests hc _ (hindices k)]

end ImbalancedChen.P1OriginalFourthQ80SparseLookup
