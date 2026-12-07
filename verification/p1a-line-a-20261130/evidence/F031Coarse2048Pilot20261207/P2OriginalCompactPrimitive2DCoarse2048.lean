import ImbalancedChen.P2OriginalCompactPrimitive2DQueryTail

/-! A fixed 2048 integration grid over the unchanged original 16384 point
table. This is the cross-prefix route selected by the F031 grid review.
Only the necessary accumulation and query layer is new: point enclosures,
real primitive estimates, zero extension, and tail slopes are reused.
No concrete prefix or outer leaf endpoint is certified by this module. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048

open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DQuery
open P2HistoricSieveTableSemantics
open Certificates.P2HistoricQ80DefectLookup

/-- The coarse endpoints are every eighth endpoint of the original grid. -/
def grid (i : ℕ) : ℚ :=
  P2OriginalCompactPrimitive2DSoundness.grid (8*i)

theorem grid_eq (i : ℕ) : grid i = 2+(i:ℚ)/2048 := by
  unfold grid P2OriginalCompactPrimitive2DSoundness.grid
  push_cast
  ring

private theorem grid_ge_two (i : ℕ) : 2 ≤ grid i := by
  rw [grid_eq]
  have hi : 0 ≤ (i:ℚ)/2048 := by positivity
  linarith only [hi]

private theorem grid_diff (i : ℕ) : grid (i+1)-grid i=1/2048 := by
  rw [grid_eq,grid_eq]
  push_cast
  ring

private theorem grid_le_succ (i : ℕ) : grid i ≤ grid (i+1) := by
  have h := grid_diff i
  linarith only [h]

def endpointWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (32768+8*(i:ℤ)) 16384).lo

def midWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (32772+8*(i:ℤ)) 16384).hi

theorem endpoint_sound (i : ℕ) :
    q80 (endpointWith (lookup tableArray) i) ≤ fbar (grid i:ℝ) := by
  unfold endpointWith
  rw [pointWith_eq _ tableArray_lookup]
  have h := P2OriginalCompactPrimitive2DTableBridge.sourceEndpointLo_sound (8*i)
  simpa only [P2OriginalCompactPrimitive2DTableBridge.sourceEndpointLo,
    grid,Nat.cast_mul,Nat.cast_ofNat] using h

theorem midpoint_sound (i : ℕ) :
    fbar (((grid i:ℝ)+(grid (i+1):ℝ))/2) ≤
      q80 (midWith (lookup tableArray) i) := by
  unfold midWith
  rw [pointWith_eq _ tableArray_lookup]
  have h := (I80_contains_iff _ _).mp
    (P2OriginalCompactQ80TableSourceOnly.point12_contains_actual
      (32772+8*(i:ℤ)) 16384 (by norm_num))
  have he : ((32772+8*(i:ℤ):ℤ):ℝ)/(16384:ℤ) =
      ((grid i:ℝ)+(grid (i+1):ℝ))/2 := by
    rw [grid_eq,grid_eq]
    push_cast
    ring
  simpa only [he,
    show ∀ z : ℤ, value z=q80 z from fun z=>by norm_num [value,scale,q80]] using h.2

/-- Exact Q80 trapezoid/midpoint accumulation; table reads stay on the
original fine point grid, including a coarse midpoint at fine offset 4. -/
def advance (reader : ℕ → HistoricNode) (i : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1+(endpointWith reader i+endpointWith reader (i+1))/4096,
   p.2+ceilDiv (midWith reader i) 2048)

private theorem lowerInt_eq (i : ℕ) (a b : ℤ) :
    lowerIncrement (grid i) (grid (i+1)) a b = (a+b)/4096 := by
  unfold lowerIncrement
  rw [grid_diff]
  have h : (1/2048:ℚ)*((a:ℚ)+(b:ℚ))/2 = ((a+b:ℤ):ℚ)/4096 := by
    push_cast
    ring
  rw [h]
  simpa using Int.floor_div_cast_of_nonneg (k := ℚ)
    (by norm_num : (0:ℤ) ≤ 4096) ((a+b:ℤ):ℚ)

private theorem upperInt_eq (i : ℕ) (a : ℤ) :
    upperIncrement (grid i) (grid (i+1)) a = ceilDiv a 2048 := by
  unfold upperIncrement ceilDiv
  rw [grid_diff]
  rw [show (1/2048:ℚ)*(a:ℚ)=(a:ℚ)/2048 by ring]
  have h : ⌊-((a:ℚ)/2048)⌋ = -⌈(a:ℚ)/2048⌉ := Int.floor_neg
  have hd : -((a:ℚ)/2048) = ((-a:ℤ):ℚ)/2048 := by push_cast; ring
  rw [hd] at h
  have hg : ⌊(((-a:ℤ):ℚ)/2048)⌋ = (-a)/2048 := by
    have hh := Int.floor_div_cast_of_nonneg (k := ℚ)
      (by norm_num : (0:ℤ) ≤ 2048) ((-a:ℤ):ℚ)
    rw [Int.floor_intCast] at hh
    exact hh
  rw [hg] at h
  omega

def prefixWith (reader : ℕ → HistoricNode) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 => advance reader i (prefixWith reader i)

/-- Only the existing analytic rounded-step theorem is used. -/
theorem prefix_sound (n : ℕ) :
    q80 (prefixWith (lookup tableArray) n).1 ≤ primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ) ≤ q80 (prefixWith (lookup tableArray) n).2 := by
  induction n with
  | zero =>
    norm_num [prefixWith,grid,P2OriginalCompactPrimitive2DSoundness.grid,q80,primitive]
  | succ n ih =>
    have h := primitive_rounded_step (grid n) (grid (n+1))
      (grid_ge_two n) (grid_le_succ n)
      (prefixWith (lookup tableArray) n).1 (prefixWith (lookup tableArray) n).2
      (endpointWith (lookup tableArray) n) (endpointWith (lookup tableArray) (n+1))
      (midWith (lookup tableArray) n) ih
      (endpoint_sound n) (endpoint_sound (n+1)) (midpoint_sound n)
    simpa only [prefixWith,advance,lowerInt_eq,upperInt_eq] using h

/-- Tail recursion permits bounded integer blocks without rebuilding the
already accepted table or recalculating preceding primitive blocks. -/
def runFrom (reader : ℕ → HistoricNode) : ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, _, p => p
  | k+1, i, p => runFrom reader k (i+1) (advance reader i p)

theorem runFrom_eq (reader : ℕ → HistoricNode) (k i : ℕ) :
    runFrom reader k i (prefixWith reader i) = prefixWith reader (i+k) := by
  induction k generalizing i with
  | zero => simp only [runFrom,Nat.add_zero]
  | succ k ih =>
    rw [runFrom,show advance reader i (prefixWith reader i)=prefixWith reader (i+1) from rfl,ih]
    congr 1
    omega

def fastPrefix (n : ℕ) : ℤ × ℤ :=
  runFrom (lookup tableArray) n 0 (0,0)

theorem fastPrefix_eq (n : ℕ) :
    fastPrefix n=prefixWith (lookup tableArray) n := by
  simpa only [fastPrefix,prefixWith,Nat.zero_add] using
    runFrom_eq (lookup tableArray) n 0

theorem fastPrefix_sound (n : ℕ) :
    q80 (fastPrefix n).1 ≤ primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ) ≤ q80 (fastPrefix n).2 := by
  rw [fastPrefix_eq]
  exact prefix_sound n

/-- Every eighth old grid cell forms one coarse integration cell. -/
def cellIndex (q : ℚ) : ℕ :=
  P2OriginalCompactPrimitive2DQuery.cellIndex q / 8

theorem cellIndex_geometry {q : ℚ} (h2 : 2 ≤ q) (h12 : q ≤ 12) :
    cellIndex q ≤ 20480 ∧ grid (cellIndex q) ≤ q ∧ q < grid (cellIndex q+1) := by
  have h := P2OriginalCompactPrimitive2DQuery.cellIndex_geometry h2 h12
  have hleft : 8*cellIndex q ≤ P2OriginalCompactPrimitive2DQuery.cellIndex q := by
    unfold cellIndex
    omega
  have hright : P2OriginalCompactPrimitive2DQuery.cellIndex q+1 ≤ 8*(cellIndex q+1) := by
    unfold cellIndex
    omega
  have mono (i j : ℕ) (hij : i≤j) :
      P2OriginalCompactPrimitive2DSoundness.grid i ≤
        P2OriginalCompactPrimitive2DSoundness.grid j := by
    unfold P2OriginalCompactPrimitive2DSoundness.grid
    have hijQ : (i:ℚ) ≤ (j:ℚ) := by exact_mod_cast hij
    exact add_le_add (le_refl (2:ℚ)) (div_le_div_of_nonneg_right
      hijQ (by norm_num : (0:ℚ) ≤ 16384))
  refine ⟨?_,(mono _ _ hleft).trans h.2.1,h.2.2.trans_le (mono _ _ hright)⟩
  unfold cellIndex
  omega

def partialQuery (q : ℚ) : ℤ × ℤ :=
  let n := cellIndex q
  let a := grid n
  let p := fastPrefix n
  (p.1+lowerIncrement a q (fastPoint a).lo (fastPoint q).lo,
   p.2+upperIncrement a q (fastPoint ((a+q)/2)).hi)

theorem partialQuery_sound (q : ℚ) (h2 : 2 ≤ q) (h12 : q ≤ 12) :
    q80 (partialQuery q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (partialQuery q).2 := by
  let n := cellIndex q
  have hm := (fastPoint_sound ((grid n+q)/2)).2
  have hm' : fbar (((grid n:ℝ)+(q:ℝ))/2) ≤
      q80 (fastPoint ((grid n+q)/2)).hi := by
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] using hm
  have h := primitive_rounded_step (grid n) q (grid_ge_two n)
    (cellIndex_geometry h2 h12).2.1
    (fastPrefix n).1 (fastPrefix n).2
    (fastPoint (grid n)).lo (fastPoint q).lo (fastPoint ((grid n+q)/2)).hi
    (fastPrefix_sound n) (fastPoint_sound (grid n)).1 (fastPoint_sound q).1 hm'
  simpa only [partialQuery,n] using h

def tailQuery (q : ℚ) : ℤ × ℤ :=
  let p := fastPrefix 20480
  (p.1+⌊(q-12)*(tailPoint.lo:ℚ)⌋,
   p.2+⌈(q-12)*(tailPoint.hi:ℚ)⌉)

private theorem constantLowerIncrement (q : ℚ) (a : ℤ) :
    lowerIncrement 12 q a a = ⌊(q-12)*(a:ℚ)⌋ := by
  unfold lowerIncrement
  congr 1
  ring

theorem tailQuery_sound (q : ℚ) (hq : 12 ≤ q) :
    q80 (tailQuery q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (tailQuery q).2 := by
  have hp := fastPrefix_sound 20480
  have hg : grid 20480=12 := by norm_num [grid_eq]
  rw [hg] at hp
  have hp' : q80 (fastPrefix 20480).1 ≤ primitive ((12:ℚ):ℝ) ∧
      primitive ((12:ℚ):ℝ) ≤ q80 (fastPrefix 20480).2 := hp
  have hqR : (12:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h0 : (12:ℝ) ≤ ((12:ℚ):ℝ) := by norm_num
  have hm : (12:ℝ) ≤ (((12:ℚ):ℝ)+(q:ℝ))/2 := by
    push_cast
    linarith
  have h := primitive_rounded_step 12 q (by norm_num) hq
    (fastPrefix 20480).1 (fastPrefix 20480).2
    tailPoint.lo tailPoint.lo tailPoint.hi hp'
    (tailPoint_sound h0).1 (tailPoint_sound hqR).1 (tailPoint_sound hm).2
  simpa only [tailQuery,constantLowerIncrement,upperIncrement] using h

/-- The original three query branches, using only the coarser primitive
prefix. Its real target and original fine-grid point supplier are unchanged. -/
def query (q : ℚ) : ℤ × ℤ :=
  if q ≤ 2 then (0,0)
  else if 12 ≤ q then tailQuery q
  else partialQuery q

theorem query_sound (q : ℚ) :
    q80 (query q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (query q).2 := by
  by_cases h2 : q ≤ 2
  · have h2R : (q:ℝ) ≤ 2 := by exact_mod_cast h2
    rw [query,if_pos h2,primitive_zero_below_two h2R]
    norm_num [q80]
  · by_cases h12 : 12 ≤ q
    · rw [query,if_neg h2,if_pos h12]
      exact tailQuery_sound q h12
    · rw [query,if_neg h2,if_neg h12]
      exact partialQuery_sound q (le_of_lt (lt_of_not_ge h2)) (le_of_lt (lt_of_not_ge h12))

end ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048.fastPrefix_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048.query_sound

