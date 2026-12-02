import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Exact occupancy of a complete residue in a possibly wrapped interval. -/
namespace ImbalancedChen.Part3.ActualCommonIntervalCompletionParsevalSourceOnly

noncomputable section
open Classical Finset

def wrappedOccupancy (L U q : ℕ) [NeZero q] (r : ZMod q) : ℕ :=
  ((Finset.Ico L U).filter (fun m : ℕ => (m : ZMod q) = r)).card

private theorem occupancy_eq_count_sub (L U q : ℕ) [NeZero q]
    (hLU : L ≤ U) (r : ZMod q) :
    wrappedOccupancy L U q r =
      U.count (fun n => n ≡ r.val [MOD q]) -
        L.count (fun n => n ≡ r.val [MOD q]) := by
  have hpred (m : ℕ) : ((m : ZMod q) = r) ↔ m ≡ r.val [MOD q] := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff m r.val q)
  have hsub : (Finset.range L).filter (fun n => n ≡ r.val [MOD q]) ⊆
      (Finset.range U).filter (fun n => n ≡ r.val [MOD q]) :=
    Finset.filter_subset_filter _ (Finset.range_mono hLU)
  have he : (Finset.Ico L U).filter (fun n => n ≡ r.val [MOD q]) =
      (Finset.range U).filter (fun n => n ≡ r.val [MOD q]) \
        (Finset.range L).filter (fun n => n ≡ r.val [MOD q]) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff,
      Finset.mem_range]
    by_cases hn : n ≡ r.val [MOD q] <;> simp [hn, and_comm]
  unfold wrappedOccupancy
  simp_rw [hpred]
  rw [he, Finset.card_sdiff_of_subset hsub,
    ← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]

/-- Every residue has either `a` or `a+1` points of an interval of length
`a*q+b`. This explicitly includes the wraparound case `a>0`. -/
theorem wrappedOccupancy_eq_quot_or_succ (L U q : ℕ) [NeZero q]
    (hLU : L ≤ U) (r : ZMod q) :
    wrappedOccupancy L U q r = (U - L) / q ∨
      wrappedOccupancy L U q r = (U - L) / q + 1 := by
  have hq : 0 < q := NeZero.pos q
  rw [occupancy_eq_count_sub L U q hLU r,
    Nat.count_modEq_card U hq r.val,
    Nat.count_modEq_card L hq r.val]
  have hU : U = L + (U - L) := by omega
  have hLmod := Nat.mod_lt L hq
  have hNmod := Nat.mod_lt (U - L) hq
  have hD : U / q = L / q + (U - L) / q +
      if q ≤ L % q + (U - L) % q then 1 else 0 := by
    nth_rw 1 [hU]
    exact Nat.add_div hq
  have hR : U % q = L % q + (U - L) % q -
      if L % q + (U - L) % q < q then 0 else q := by
    nth_rw 1 [hU]
    exact Nat.add_mod_eq_sub
  generalize ha : L / q = a at *
  generalize hb : (U - L) / q = b at *
  by_cases hc : q ≤ L % q + (U - L) % q
  · have ht : ¬L % q + (U - L) % q < q := not_lt_of_ge hc
    simp only [if_pos hc, if_neg ht] at hD hR
    rw [hD, hR]
    split_ifs <;> omega
  · have ht : L % q + (U - L) % q < q := lt_of_not_ge hc
    simp only [if_neg hc, if_pos ht, Nat.add_zero, Nat.sub_zero] at hD hR
    rw [hD, hR]
    split_ifs <;> omega

end
end ImbalancedChen.Part3.ActualCommonIntervalCompletionParsevalSourceOnly
