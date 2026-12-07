import ImbalancedChen.P2OriginalCompactPrimitive2DQuery

/-! Remaining branches of the original Primitive.p query. The tail slopes
are exactly the last historical node's ll/12 and ceil(hh/12). -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DQuery

open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DFast
open P2HistoricSieveTableSemantics
open P2HistoricSieveStateInduction
open P2OriginalCompactQ80TableSourceOnly
open OriginalU2CoupledRecurrenceSourceOnly
open Certificates.P2HistoricQ80DefectLookup

def tailPoint : I80 :=
  ⟨(lookup tableArray 196608).ll / 12,
    ceilDiv (lookup tableArray 196608).hh 12⟩

theorem tailPoint_sound {s : ℝ} (hs : 12 ≤ s) :
    q80 tailPoint.lo ≤ fbar s ∧ fbar s ≤ q80 tailPoint.hi := by
  have hM := table12_encloses_actual 196608 (by norm_num) (by norm_num)
  dsimp only [Encloses] at hM
  have heL : endpointL (cellLeft 196608) = L 12 := by
    norm_num [cellLeft, endpointL_eq_L (s := (12 : ℝ)) (by norm_num)]
  have heH : endpointH (cellLeft 196608) = H 12 := by
    norm_num [cellLeft, endpointH_eq_H (s := (12 : ℝ)) (by norm_num)]
  rw [heL, heH] at hM
  have h := (I80_contains_iff _ _).mp
    (tail_query_transport 12 (by norm_num) hs hM.1.1 hM.2.2)
  have hnode := congrFun tableArray_lookup 196608
  unfold tailPoint
  rw [hnode]
  simpa only [Nat.cast_ofNat,
    show ∀ z : ℤ, value z = q80 z from fun z => by norm_num [value, scale, q80]] using h

def tailQuery (q : ℚ) : ℤ × ℤ :=
  let p := fastPrimitive 163840
  (p.1 + ⌊(q-12)*(tailPoint.lo : ℚ)⌋,
    p.2 + ⌈(q-12)*(tailPoint.hi : ℚ)⌉)

private theorem constantLowerIncrement (q : ℚ) (a : ℤ) :
    lowerIncrement 12 q a a = ⌊(q-12)*(a : ℚ)⌋ := by
  unfold lowerIncrement
  congr 1
  ring

theorem tailQuery_sound (q : ℚ) (hq : 12 ≤ q) :
    q80 (tailQuery q).1 ≤ primitive (q : ℝ) ∧
      primitive (q : ℝ) ≤ q80 (tailQuery q).2 := by
  have hp := fastPrimitive_sound 163840
  have hg : grid 163840 = 12 := by norm_num [grid]
  rw [hg] at hp
  have hp' : q80 (fastPrimitive 163840).1 ≤ primitive ((12 : ℚ) : ℝ) ∧
      primitive ((12 : ℚ) : ℝ) ≤ q80 (fastPrimitive 163840).2 := hp
  have hqR : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h0 : (12 : ℝ) ≤ ((12 : ℚ) : ℝ) := by norm_num
  have hm : (12 : ℝ) ≤ (((12 : ℚ) : ℝ)+(q : ℝ))/2 := by
    push_cast
    linarith
  have hstep := primitive_rounded_step 12 q (by norm_num) hq
    (fastPrimitive 163840).1 (fastPrimitive 163840).2
    tailPoint.lo tailPoint.lo tailPoint.hi hp'
    (tailPoint_sound h0).1 (tailPoint_sound hqR).1 (tailPoint_sound hm).2
  simpa only [tailQuery, constantLowerIncrement, upperIncrement] using hstep

/-- All three branches of the actual original rational primitive query. -/
def query (q : ℚ) : ℤ × ℤ :=
  if q ≤ 2 then (0,0)
  else if 12 ≤ q then tailQuery q
  else partialQuery q

theorem query_sound (q : ℚ) :
    q80 (query q).1 ≤ primitive (q : ℝ) ∧
      primitive (q : ℝ) ≤ q80 (query q).2 := by
  by_cases h2 : q ≤ 2
  · have h2R : (q : ℝ) ≤ 2 := by exact_mod_cast h2
    rw [query, if_pos h2, primitive_zero_below_two h2R]
    norm_num [q80]
  · by_cases h12 : 12 ≤ q
    · rw [query, if_neg h2, if_pos h12]
      exact tailQuery_sound q h12
    · rw [query, if_neg h2, if_neg h12]
      exact partialQuery_sound q (le_of_lt (lt_of_not_ge h2)) (le_of_lt (lt_of_not_ge h12))

end ImbalancedChen.P2OriginalCompactPrimitive2DQuery

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DQuery.tailPoint_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DQuery.tailQuery_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DQuery.query_sound
