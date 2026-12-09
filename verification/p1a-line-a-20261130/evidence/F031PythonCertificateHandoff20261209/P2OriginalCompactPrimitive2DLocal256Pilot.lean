import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256
import ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot
import Batteries.Tactic.OpenPrivate

/-! Bounded Local256 certificate over the first sixteen fixed cells.
The 1024 original point rows are already accepted in Block0007. Only
the new directed integration increments are evaluated. The last-eight
interval uses the proved identity of integer increment sums, not a
subtraction rule for two real primitive enclosures. No outer leaf or
complete F031 bound is asserted here. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot

open P2HistoricSieveTableSemantics
open P2OriginalCompactPrimitive2DFast (lookup tableArray)
open P2OriginalCompactPrimitive2DCheckedRows
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLocal256

open private point_grid_congr from
  ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot

private theorem advance_congr (a b : Reader) (i : ℕ) (hi : i < 2560)
    (h : ∀ j, j ≤ 32768+64*(i+1) → a j=b j) (p : ℤ × ℤ) :
    advance a i p=advance b i p := by
  have h0 := point_grid_congr a b (64*i) (by omega) (h _ (by omega))
  have h1 := point_grid_congr a b (64*(i+1)) (by omega) (h _ (by omega))
  have hm := point_grid_congr a b (64*i+32) (by omega) (h _ (by omega))
  have hmi : (32768:ℤ)+((64*i+32:ℕ):ℤ)=32800+64*(i:ℤ) := by
    push_cast
    ring
  rw [hmi] at hm
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h0 h1
  unfold advance endpointWith midWith
  rw [h0,h1,hm]

private theorem run_congr (a b : Reader) (k i : ℕ) (p : ℤ × ℤ)
    (hi : i+k ≤ 2560)
    (h : ∀ j, j ≤ 32768+64*(i+k) → a j=b j) :
    runFrom a k i p=runFrom b k i p := by
  induction k generalizing i p with
  | zero => rfl
  | succ k ih =>
    rw [runFrom,runFrom,
      advance_congr a b i (by omega) (fun j hj => h j (by omega))]
    exact ih (i+1) _ (by omega) (fun j hj => h j (by omega))

/-- This reuses the original point-prefix proof without replaying its recurrence. -/
theorem prefix_from_accepted_rows (reader : Reader) (n : ℕ)
    (hn : n ≤ 2560) (hrows : PrefixOK (32768+64*n) reader) :
    fastPrefix n=runFrom reader n 0 (0,0) := by
  unfold fastPrefix
  exact run_congr _ _ _ _ _ (by omega)
    (fun j hj => hrows j (by omega))

theorem pilot8_evaluated :
    runFrom F031CheckedRows.reader0007 8 0 (0,0)=
      (289070511070567992213,289139844903592874629) := by
  decide +kernel

theorem pilot16_evaluated :
    runFrom F031CheckedRows.reader0007 16 0 (0,0)=
      (1133159005214601562132,1133292568179970029247) := by
  decide +kernel

theorem pilot8_exact :
    fastPrefix 8=(289070511070567992213,289139844903592874629) := by
  have hrows : PrefixOK (32768+64*8) F031CheckedRows.reader0007 := by
    intro i hi
    exact F031CheckedRows.prefix0007 i (by omega)
  exact (prefix_from_accepted_rows F031CheckedRows.reader0007 8 (by decide) hrows).trans
    pilot8_evaluated

theorem pilot16_exact :
    fastPrefix 16=(1133159005214601562132,1133292568179970029247) :=
  (prefix_from_accepted_rows F031CheckedRows.reader0007 16 (by decide)
    F031CheckedRows.prefix0007).trans pilot16_evaluated

private theorem prefix_eq_fastPrefix (n : ℕ) :
    prefixWith (lookup tableArray) n=fastPrefix n := by
  simpa only [fastPrefix,prefixWith,Nat.zero_add] using
    (runFrom_eq (lookup tableArray) n 0).symm

/-- The last eight cells have their own direct interval enclosure. -/
theorem pilot_last8_exact :
    cells 8 16=(844088494144033569919,844152723276377154618) := by
  unfold cells
  rw [runFrom_eq_prefix_difference _ 8 16 (by decide),
    prefix_eq_fastPrefix,prefix_eq_fastPrefix,pilot16_exact,pilot8_exact]
  norm_num

theorem pilot16_actual :
    q80 1133159005214601562132 ≤ primitive ((33:ℝ)/16) ∧
      primitive ((33:ℝ)/16) ≤ q80 1133292568179970029247 := by
  have h := fastPrefix_sound 16
  rw [pilot16_exact] at h
  norm_num [grid_eq] at h
  exact h

theorem pilot_last8_actual :
    q80 844088494144033569919 ≤
        (∫ u in ((65:ℝ)/32)..((33:ℝ)/16), fbar u) ∧
      (∫ u in ((65:ℝ)/32)..((33:ℝ)/16), fbar u) ≤
        q80 844152723276377154618 := by
  have h := cells_sound 8 16 (by decide)
  rw [pilot_last8_exact] at h
  norm_num [grid_eq] at h
  exact h

end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot.pilot16_evaluated
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot.pilot16_actual
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot.pilot_last8_actual
