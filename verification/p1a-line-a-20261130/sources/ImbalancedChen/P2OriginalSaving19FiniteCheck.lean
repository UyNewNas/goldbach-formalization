import ImbalancedChen.P2OriginalSaving19CellSoundness
import Mathlib.Data.List.FinRange

/-! A single Boolean traversal of a finite original batch. The soundness
proof converts the kernel-checked Boolean into all original propositions. -/
namespace ImbalancedChen.P2OriginalSaving19FiniteCheck

def allFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem allFin_sound {n : Nat} (p : Fin n → Bool)
    (h : allFin p = true) (i : Fin n) : p i = true := by
  exact List.all_eq_true.mp h i (by simp)

theorem check_sound {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)]
    (h : allFin (fun i => decide (p i)) = true) (i : Fin n) : p i :=
  of_decide_eq_true (allFin_sound _ h i)

#print axioms check_sound
end ImbalancedChen.P2OriginalSaving19FiniteCheck
