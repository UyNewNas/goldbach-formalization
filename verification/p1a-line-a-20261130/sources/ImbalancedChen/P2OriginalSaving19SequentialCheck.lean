import ImbalancedChen.P2OriginalSaving19PackedRowCertificate

/-! Consume each certificate once in the finite Boolean computation instead
of repeatedly reducing a large random-access certificate array. -/
namespace ImbalancedChen.P2OriginalSaving19SequentialCheck

def checkSeq {α : Type*} (f : Nat → α → Bool) (start : Nat) : List α → Bool
  | [] => true
  | x :: xs => f start x && checkSeq f (start + 1) xs

theorem checkSeq_sound {α : Type*} (f : Nat → α → Bool)
    (xs : List α) (start : Nat) (h : checkSeq f start xs = true)
    (i : Fin xs.length) : f (start + i.val) xs[i.val] = true := by
  induction xs generalizing start with
  | nil => exact i.elim0
  | cons x xs ih =>
    have hp : f start x = true ∧ checkSeq f (start + 1) xs = true := by
      simpa [checkSeq] using h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · have hh := ih (start + 1) hp.2 j
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

#print axioms checkSeq_sound
end ImbalancedChen.P2OriginalSaving19SequentialCheck
