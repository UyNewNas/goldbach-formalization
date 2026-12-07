import ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048
import Block0007

/-! One bounded cross2048 certificate. The original accepted 1024 point
rows are reused through PrefixOK; only the 128 new coarse integration
increments are evaluated. This does not certify a complete primitive
table, an outer leaf endpoint, or new physical-domain coverage. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot

open P2HistoricSieveTableSemantics
open P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
open P2OriginalCompactPrimitive2DSoundness
open Certificates.P2HistoricQ80DefectLookup

/-- A coarse endpoint or midpoint is an exact node of the original fine
grid, so both fields depend on this single certified node. -/
private theorem point_grid_congr (a b : Reader) (i : ℕ) (hi : i ≤ 163840)
    (h : a (32768+i)=b (32768+i)) :
    pointWith a (32768+(i:ℤ)) 16384 =
      pointWith b (32768+(i:ℤ)) 16384 := by
  unfold pointWith
  have hn : ¬(32768+(i:ℤ)>12*16384) := by omega
  by_cases hz : 32768+(i:ℤ)≤2*16384
  · simp only [if_pos hz]
  · simp only [if_neg hz,if_neg hn,numerator]
    have hq : queryIndex 16384 (32768+(i:ℤ)) 16384=32768+i := by
      unfold queryIndex
      omega
    have hr : queryResidual 16384 (32768+(i:ℤ)) 16384=0 := by
      unfold queryResidual
      omega
    simp only [hq,hr,h,if_true]

private theorem advance_congr (a b : Reader) (i : ℕ) (hi : i < 20480)
    (h : ∀ j, j ≤ 32768+8*(i+1) → a j=b j) (p : ℤ × ℤ) :
    P2OriginalCompactPrimitive2DCoarse2048.advance a i p =
      P2OriginalCompactPrimitive2DCoarse2048.advance b i p := by
  have h0 := point_grid_congr a b (8*i) (by omega) (h _ (by omega))
  have h1 := point_grid_congr a b (8*(i+1)) (by omega) (h _ (by omega))
  have hm := point_grid_congr a b (8*i+4) (by omega) (h _ (by omega))
  have hmi : (32768:ℤ)+((8*i+4:ℕ):ℤ)=32772+8*(i:ℤ) := by
    push_cast
    ring
  rw [hmi] at hm
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h0 h1
  unfold P2OriginalCompactPrimitive2DCoarse2048.advance
    P2OriginalCompactPrimitive2DCoarse2048.endpointWith
    P2OriginalCompactPrimitive2DCoarse2048.midWith
  rw [h0,h1,hm]

private theorem run_congr (a b : Reader) (k i : ℕ) (p : ℤ × ℤ)
    (hi : i+k ≤ 20480)
    (h : ∀ j, j ≤ 32768+8*(i+k) → a j=b j) :
    P2OriginalCompactPrimitive2DCoarse2048.runFrom a k i p =
      P2OriginalCompactPrimitive2DCoarse2048.runFrom b k i p := by
  induction k generalizing i p with
  | zero => rfl
  | succ k ih =>
    rw [P2OriginalCompactPrimitive2DCoarse2048.runFrom,
      P2OriginalCompactPrimitive2DCoarse2048.runFrom,
      advance_congr a b i (by omega) (fun j hj => h j (by omega))]
    exact ih (i+1) _ (by omega) (fun j hj => h j (by omega))

/-- Reuse an already accepted original table prefix without checking its
recurrence again. This equality binds the numerical block to the actual
coarse primitive used by the query theorem. -/
theorem prefix_from_accepted_rows (reader : Reader) (n : ℕ)
    (hn : n ≤ 20480) (hrows : PrefixOK (32768+8*n) reader) :
    P2OriginalCompactPrimitive2DCoarse2048.fastPrefix n =
      P2OriginalCompactPrimitive2DCoarse2048.runFrom reader n 0 (0,0) := by
  unfold P2OriginalCompactPrimitive2DCoarse2048.fastPrefix
  exact run_congr _ _ _ _ _ (by omega)
    (fun j hj => hrows j (by omega))

theorem pilot128_evaluated :
    P2OriginalCompactPrimitive2DCoarse2048.runFrom F031CheckedRows.reader0007
      128 0 (0,0) =
        (1133246655479355681421,1133248743112553466882) := by
  decide +kernel

theorem pilot128_exact :
    P2OriginalCompactPrimitive2DCoarse2048.fastPrefix 128 =
      (1133246655479355681421,1133248743112553466882) :=
  (prefix_from_accepted_rows F031CheckedRows.reader0007 128 (by decide)
    F031CheckedRows.prefix0007).trans pilot128_evaluated

theorem pilot128_primitive :
    q80 1133246655479355681421 ≤ primitive ((33:ℝ)/16) ∧
      primitive ((33:ℝ)/16) ≤ q80 1133248743112553466882 := by
  have hg : P2OriginalCompactPrimitive2DCoarse2048.grid 128 = (33:ℚ)/16 := by
    norm_num [P2OriginalCompactPrimitive2DCoarse2048.grid_eq]
  simpa only [pilot128_exact,hg,Prod.fst,Prod.snd,Rat.cast_div,Rat.cast_ofNat] using
    P2OriginalCompactPrimitive2DCoarse2048.fastPrefix_sound 128

end ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot.prefix_from_accepted_rows
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot.pilot128_exact
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Pilot.pilot128_primitive
