import ImbalancedChen.P2OriginalCompactPrimitive2DFast

/-! Actual Q80 partial-cell query on the frozen 16384 grid. Reuses the
historical table and primitive prefix, without new point or numeric hypotheses. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DQuery

open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DFast
open P2HistoricSieveTableSemantics
open P2OriginalCompactQ80TableSourceOnly
open OriginalU2CoupledRecurrenceSourceOnly
open Certificates.P2HistoricQ80DefectLookup

def fastPoint (q : ℚ) : I80 := pointWith (lookup tableArray) q.num (q.den : ℤ)

theorem fastPoint_eq (q : ℚ) : fastPoint q = sf 16384 12 q := by
  unfold fastPoint sf
  exact pointWith_eq _ tableArray_lookup _ _

theorem fastPoint_sound (q : ℚ) :
    q80 (fastPoint q).lo ≤ fbar (q : ℝ) ∧
      fbar (q : ℝ) ≤ q80 (fastPoint q).hi := by
  rw [fastPoint_eq]
  have h := (I80_contains_iff _ _).mp (sf12_contains_actual q)
  simpa only [show ∀ z : ℤ, value z = q80 z from fun z => by norm_num [value, scale, q80]] using h

def cellIndex (q : ℚ) : ℕ := originalQueryIndex q - 32768

theorem cellIndex_geometry {q : ℚ} (h2 : 2 ≤ q) (h12 : q ≤ 12) :
    cellIndex q ≤ 163840 ∧ grid (cellIndex q) ≤ q ∧ q < grid (cellIndex q + 1) := by
  obtain ⟨hl, hu, _, _, hleft, hright⟩ := original_query_cell_geometry h2 h12
  have he : (cellIndex q : ℚ) = (originalQueryIndex q : ℚ) - 32768 := by
    unfold cellIndex
    rw [Nat.cast_sub hl]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold cellIndex
    omega
  · unfold grid
    rw [he]
    linarith only [hleft]
  · unfold grid
    push_cast
    rw [he]
    linarith only [hright]

def partialQuery (q : ℚ) : ℤ × ℤ :=
  let n := cellIndex q
  let a := grid n
  let p := fastPrimitive n
  (p.1 + lowerIncrement a q (fastPoint a).lo (fastPoint q).lo,
   p.2 + upperIncrement a q (fastPoint ((a+q)/2)).hi)

private theorem grid_ge_two (n : ℕ) : 2 ≤ grid n := by
  unfold grid
  have hn : 0 ≤ (n : ℚ)/16384 := by positivity
  linarith

theorem partialQuery_sound (q : ℚ) (h2 : 2 ≤ q) (h12 : q ≤ 12) :
    q80 (partialQuery q).1 ≤ primitive (q : ℝ) ∧
      primitive (q : ℝ) ≤ q80 (partialQuery q).2 := by
  let n := cellIndex q
  have ha : 2 ≤ grid n := grid_ge_two n
  have hq : grid n ≤ q := (cellIndex_geometry h2 h12).2.1
  have hm := (fastPoint_sound ((grid n + q)/2)).2
  have hm' : fbar (((grid n : ℝ)+(q : ℝ))/2) ≤
      q80 (fastPoint ((grid n+q)/2)).hi := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using hm
  have hstep := primitive_rounded_step (grid n) q ha hq
    (fastPrimitive n).1 (fastPrimitive n).2
    (fastPoint (grid n)).lo (fastPoint q).lo (fastPoint ((grid n+q)/2)).hi
    (fastPrimitive_sound n) (fastPoint_sound (grid n)).1 (fastPoint_sound q).1 hm'
  simpa only [partialQuery, n] using hstep

end ImbalancedChen.P2OriginalCompactPrimitive2DQuery

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DQuery.partialQuery_sound
