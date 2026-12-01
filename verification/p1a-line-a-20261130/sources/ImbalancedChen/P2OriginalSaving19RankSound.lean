import ImbalancedChen.P2OriginalSaving19CellSoundness
import Mathlib.Order.Fin.Basic

/-! A finite rank certificate for the original lifting-plane test values.
The untrusted sorting producer supplies two maps. The kernel checks their
left inverse and strict adjacent values, rather than evaluating a sorting
algorithm inside the kernel. -/
namespace ImbalancedChen.P2OriginalSaving19RankSound

theorem injective_of_sorted_rank {n : ℕ}
    (value : Fin (n+1) → ℚ)
    (rank back : Fin (n+1) → Fin (n+1))
    (hback : ∀ i, back (rank i) = i)
    (hlt : ∀ i : Fin n, value (back i.castSucc) < value (back i.succ)) :
    Function.Injective value := by
  have hm : StrictMono (fun i => value (back i)) :=
    Fin.strictMono_iff_lt_succ.mpr hlt
  intro i j he
  have hr : rank i = rank j := hm.injective (by simpa only [hback] using he)
  calc
    i = back (rank i) := (hback i).symm
    _ = back (rank j) := congrArg back hr
    _ = j := hback j

#print axioms injective_of_sorted_rank
end ImbalancedChen.P2OriginalSaving19RankSound
