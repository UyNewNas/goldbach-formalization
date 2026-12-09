import ImbalancedChen.P2OriginalCompactPrimitive2DQueryTail
import Batteries.Tactic.OpenPrivate

/-! Fixed local-interval integration on the 1/256 grid.  The actual lower
sieve factor, original 1/16384 point table, and tail slopes are unchanged.
Whole cells are sums of directed increments.  The prefix-difference
identity below is an identity of those integer sums, never subtraction
of two lower or two upper bounds for the real primitive.

This is the interval supplier required by the original ref443 block.
It certifies no concrete point table, numerical block, or outer leaf. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DQuery
open P2HistoricSieveTableSemantics
open OriginalU2CoupledRecurrenceSourceOnly
open Certificates.P2HistoricQ80DefectLookup

open private lowerIncrement_sound upperIncrement_sound
  from ImbalancedChen.P2OriginalCompactPrimitive2DSoundness

private theorem q80_add (a b : ℤ) : q80 (a+b)=q80 a+q80 b := by
  unfold q80
  push_cast
  ring

private theorem integral_add (a b c : ℝ) :
    (∫ u in a..b, fbar u)+(∫ u in b..c, fbar u)=∫ u in a..c, fbar u := by
  exact intervalIntegral.integral_add_adjacent_intervals
    (continuous_actualExtendedThirdLowerFactor.intervalIntegrable (μ := volume) a b)
    (continuous_actualExtendedThirdLowerFactor.intervalIntegrable (μ := volume) b c)

/-- Apply the already accepted trapezoid/midpoint theorem to one direct
interval, with the already accepted directed integer rounding. -/
private theorem rounded_cell_sound (a b : ℚ) (ha : 2≤a) (hab : a≤b)
    (f0 f1 mid : ℤ)
    (h0 : q80 f0≤fbar (a:ℝ)) (h1 : q80 f1≤fbar (b:ℝ))
    (hm : fbar (((a:ℝ)+(b:ℝ))/2)≤q80 mid) :
    q80 (lowerIncrement a b f0 f1)≤(∫ u in (a:ℝ)..(b:ℝ),fbar u) ∧
      (∫ u in (a:ℝ)..(b:ℝ),fbar u)≤q80 (upperIncrement a b mid) := by
  have haR : (2:ℝ)≤(a:ℝ) := by exact_mod_cast ha
  have habR : (a:ℝ)≤(b:ℝ) := by exact_mod_cast hab
  have hw : 0≤(b:ℝ)-(a:ℝ) := sub_nonneg.mpr habR
  have h := primitive_cell_bounds haR habR
  refine ⟨(lowerIncrement_sound a b f0 f1).trans ?_,
    h.2.trans ((mul_le_mul_of_nonneg_left hm hw).trans
      (upperIncrement_sound a b mid))⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h0 h1) hw)
    (by norm_num : (0:ℝ)≤2)).trans h.1

/-- The two partial cells use the original point encloser directly. -/
def step (s t : ℚ) : ℤ × ℤ :=
  if t≤s then (0,0) else
    (lowerIncrement s t (fastPoint s).lo (fastPoint t).lo,
      upperIncrement s t (fastPoint ((s+t)/2)).hi)

theorem step_sound (s t : ℚ) (hs : 2≤s) (hst : s≤t) :
    q80 (step s t).1≤(∫ u in (s:ℝ)..(t:ℝ),fbar u) ∧
      (∫ u in (s:ℝ)..(t:ℝ),fbar u)≤q80 (step s t).2 := by
  by_cases hts : t≤s
  · have he : s=t := le_antisymm hst hts
    subst t
    simp [step,q80]
  · have hm : fbar (((s:ℝ)+(t:ℝ))/2)≤
        q80 (fastPoint ((s+t)/2)).hi := by
      simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] using
        (fastPoint_sound ((s+t)/2)).2
    simpa only [step,if_neg hts] using
      rounded_cell_sound s t hs hst (fastPoint s).lo (fastPoint t).lo
        (fastPoint ((s+t)/2)).hi
        (fastPoint_sound s).1 (fastPoint_sound t).1 hm

/-- One local cell is exactly 64 of the original fine point-grid cells. -/
def grid (i : ℕ) : ℚ :=
  P2OriginalCompactPrimitive2DSoundness.grid (64*i)

theorem grid_eq (i : ℕ) : grid i=2+(i:ℚ)/256 := by
  unfold grid P2OriginalCompactPrimitive2DSoundness.grid
  push_cast
  ring

private theorem grid_ge_two (i : ℕ) : 2≤grid i := by
  rw [grid_eq]
  have h : 0≤(i:ℚ)/256 := by positivity
  linarith only [h]

private theorem grid_diff (i : ℕ) : grid (i+1)-grid i=1/256 := by
  rw [grid_eq,grid_eq]
  push_cast
  ring

private theorem grid_mono {i j : ℕ} (hij : i≤j) : grid i≤grid j := by
  rw [grid_eq,grid_eq]
  have h : (i:ℚ)≤(j:ℚ) := by exact_mod_cast hij
  exact add_le_add_left (div_le_div_of_nonneg_right h (by norm_num)) 2

def endpointWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (32768+64*(i:ℤ)) 16384).lo

def midWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (32800+64*(i:ℤ)) 16384).hi

theorem endpoint_sound (i : ℕ) :
    q80 (endpointWith (lookup tableArray) i)≤fbar (grid i:ℝ) := by
  unfold endpointWith
  rw [pointWith_eq _ tableArray_lookup]
  have h := P2OriginalCompactPrimitive2DTableBridge.sourceEndpointLo_sound (64*i)
  simpa only [P2OriginalCompactPrimitive2DTableBridge.sourceEndpointLo,
    grid,Nat.cast_mul,Nat.cast_ofNat] using h

theorem midpoint_sound (i : ℕ) :
    fbar (((grid i:ℝ)+(grid (i+1):ℝ))/2)≤
      q80 (midWith (lookup tableArray) i) := by
  unfold midWith
  rw [pointWith_eq _ tableArray_lookup]
  have h := (I80_contains_iff _ _).mp
    (P2OriginalCompactQ80TableSourceOnly.point12_contains_actual
      (32800+64*(i:ℤ)) 16384 (by norm_num))
  have he : ((32800+64*(i:ℤ):ℤ):ℝ)/(16384:ℤ)=
      ((grid i:ℝ)+(grid (i+1):ℝ))/2 := by
    rw [grid_eq,grid_eq]
    push_cast
    ring
  simpa only [he,
    show ∀ z : ℤ, value z=q80 z from fun z=>by norm_num [value,scale,q80]] using h.2

def advance (reader : ℕ → HistoricNode) (i : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1+(endpointWith reader i+endpointWith reader (i+1))/512,
    p.2+ceilDiv (midWith reader i) 256)

private theorem lowerInt_eq (i : ℕ) (a b : ℤ) :
    lowerIncrement (grid i) (grid (i+1)) a b=(a+b)/512 := by
  unfold lowerIncrement
  rw [grid_diff]
  have h : (1/256:ℚ)*((a:ℚ)+(b:ℚ))/2=((a+b:ℤ):ℚ)/512 := by
    push_cast
    ring
  rw [h]
  simpa using Int.floor_div_cast_of_nonneg (k := ℚ)
    (by norm_num : (0:ℤ)≤512) ((a+b:ℤ):ℚ)

private theorem upperInt_eq (i : ℕ) (a : ℤ) :
    upperIncrement (grid i) (grid (i+1)) a=ceilDiv a 256 := by
  unfold upperIncrement ceilDiv
  rw [grid_diff]
  rw [show (1/256:ℚ)*(a:ℚ)=(a:ℚ)/256 by ring]
  have h : ⌊-((a:ℚ)/256)⌋ = -⌈(a:ℚ)/256⌉ := Int.floor_neg
  have hd : -((a:ℚ)/256)=((-a:ℤ):ℚ)/256 := by push_cast; ring
  rw [hd] at h
  have hg : ⌊(((-a:ℤ):ℚ)/256)⌋ = (-a)/256 := by
    have hh := Int.floor_div_cast_of_nonneg (k := ℚ)
      (by norm_num : (0:ℤ)≤256) ((-a:ℤ):ℚ)
    rw [Int.floor_intCast] at hh
    exact hh
  rw [hg] at h
  omega

private theorem advance_zero_sound (i : ℕ) :
    q80 (advance (lookup tableArray) i (0,0)).1≤
      (∫ u in (grid i:ℝ)..(grid (i+1):ℝ),fbar u) ∧
      (∫ u in (grid i:ℝ)..(grid (i+1):ℝ),fbar u)≤
        q80 (advance (lookup tableArray) i (0,0)).2 := by
  have h := rounded_cell_sound (grid i) (grid (i+1)) (grid_ge_two i)
    (grid_mono (Nat.le_succ i))
    (endpointWith (lookup tableArray) i) (endpointWith (lookup tableArray) (i+1))
    (midWith (lookup tableArray) i)
    (endpoint_sound i) (endpoint_sound (i+1)) (midpoint_sound i)
  simpa only [lowerInt_eq,upperInt_eq,advance,zero_add] using h

def prefixWith (reader : ℕ → HistoricNode) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 => advance reader i (prefixWith reader i)

def runFrom (reader : ℕ → HistoricNode) : ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, _, p => p
  | k+1, i, p => runFrom reader k (i+1) (advance reader i p)

theorem runFrom_eq (reader : ℕ → HistoricNode) (k i : ℕ) :
    runFrom reader k i (prefixWith reader i)=prefixWith reader (i+k) := by
  induction k generalizing i with
  | zero => simp only [runFrom,Nat.add_zero]
  | succ k ih =>
    rw [runFrom,
      show advance reader i (prefixWith reader i)=prefixWith reader (i+1) from rfl,ih]
    congr 1
    omega

theorem runFrom_translation (reader : ℕ → HistoricNode) (k i : ℕ) (p : ℤ × ℤ) :
    runFrom reader k i p=
      (p.1+(runFrom reader k i (0,0)).1,
        p.2+(runFrom reader k i (0,0)).2) := by
  induction k generalizing i p with
  | zero => simp only [runFrom,Prod.fst,Prod.snd,add_zero,Prod.mk.eta]
  | succ k ih =>
    simp only [runFrom]
    rw [ih (i+1) (advance reader i p),ih (i+1) (advance reader i (0,0))]
    simp only [advance,Prod.fst,Prod.snd,zero_add]
    congr 1 <;> ring

/-- The cumulative integers differ by exactly the local increment sum.
This is established algebraically before any comparison with a real integral. -/
theorem runFrom_eq_prefix_difference (reader : ℕ → HistoricNode) (i j : ℕ)
    (hij : i≤j) :
    runFrom reader (j-i) i (0,0)=
      ((prefixWith reader j).1-(prefixWith reader i).1,
        (prefixWith reader j).2-(prefixWith reader i).2) := by
  have h := runFrom_eq reader (j-i) i
  rw [Nat.add_sub_of_le hij,runFrom_translation] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [Prod.fst,Prod.snd] at h0 h1
  ext <;> dsimp only [Prod.fst,Prod.snd] <;> omega

/-- Direct interval sum; no prefix enclosure is subtracted in this proof. -/
theorem runFrom_zero_sound (k i : ℕ) :
    q80 (runFrom (lookup tableArray) k i (0,0)).1≤
      (∫ u in (grid i:ℝ)..(grid (i+k):ℝ),fbar u) ∧
      (∫ u in (grid i:ℝ)..(grid (i+k):ℝ),fbar u)≤
        q80 (runFrom (lookup tableArray) k i (0,0)).2 := by
  induction k generalizing i with
  | zero => simp [runFrom,q80]
  | succ k ih =>
    have hs := advance_zero_sound i
    have ht := ih (i+1)
    have hadd := integral_add (grid i:ℝ) (grid (i+1):ℝ) (grid (i+1+k):ℝ)
    have hindex : i+(k+1)=i+1+k := by omega
    rw [runFrom,runFrom_translation,hindex]
    simp only [Prod.fst,Prod.snd,q80_add]
    rw [← hadd]
    exact ⟨add_le_add hs.1 ht.1,add_le_add hs.2 ht.2⟩

def cells (i j : ℕ) : ℤ × ℤ :=
  runFrom (lookup tableArray) (j-i) i (0,0)

theorem cells_sound (i j : ℕ) (hij : i≤j) :
    q80 (cells i j).1≤(∫ u in (grid i:ℝ)..(grid j:ℝ),fbar u) ∧
      (∫ u in (grid i:ℝ)..(grid j:ℝ),fbar u)≤q80 (cells i j).2 := by
  simpa only [cells,Nat.add_sub_of_le hij] using runFrom_zero_sound (j-i) i

def fastPrefix (n : ℕ) : ℤ × ℤ :=
  runFrom (lookup tableArray) n 0 (0,0)

theorem fastPrefix_sound (n : ℕ) :
    q80 (fastPrefix n).1≤primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ)≤q80 (fastPrefix n).2 := by
  simpa only [fastPrefix,Nat.zero_add,grid,
    P2OriginalCompactPrimitive2DSoundness.grid,Nat.cast_zero,zero_div,add_zero,
    Nat.mul_zero,primitive] using runFrom_zero_sound n 0

def cellIndex (q : ℚ) : ℕ :=
  P2OriginalCompactPrimitive2DQuery.cellIndex q / 64

theorem cellIndex_geometry {q : ℚ} (h2 : 2≤q) (h12 : q≤12) :
    cellIndex q≤2560 ∧ grid (cellIndex q)≤q ∧ q<grid (cellIndex q+1) := by
  have h := P2OriginalCompactPrimitive2DQuery.cellIndex_geometry h2 h12
  have hl : 64*cellIndex q≤P2OriginalCompactPrimitive2DQuery.cellIndex q := by
    unfold cellIndex
    omega
  have hr : P2OriginalCompactPrimitive2DQuery.cellIndex q+1≤64*(cellIndex q+1) := by
    unfold cellIndex
    omega
  have mono (i j : ℕ) (hij : i≤j) :
      P2OriginalCompactPrimitive2DSoundness.grid i≤
        P2OriginalCompactPrimitive2DSoundness.grid j := by
    unfold P2OriginalCompactPrimitive2DSoundness.grid
    have hijQ : (i:ℚ)≤(j:ℚ) := by exact_mod_cast hij
    exact add_le_add_left (div_le_div_of_nonneg_right hijQ (by norm_num)) 2
  refine ⟨?_,(mono _ _ hl).trans h.2.1,h.2.2.trans_le (mono _ _ hr)⟩
  unfold cellIndex
  omega

/-- Relative ceiling index, with the grid point itself kept unchanged. -/
def ceilIndex (q : ℚ) : ℕ :=
  if grid (cellIndex q)=q then cellIndex q else cellIndex q+1

private theorem ceilIndex_ge {q : ℚ} (h2 : 2≤q) (h12 : q≤12) :
    q≤grid (ceilIndex q) := by
  unfold ceilIndex
  split_ifs with he
  · exact le_of_eq he.symm
  · exact le_of_lt (cellIndex_geometry h2 h12).2.2

/-- Inside [2,12]: two partial cells and the complete cells between them. -/
def middle (s t : ℚ) : ℤ × ℤ :=
  let i := ceilIndex s
  let j := cellIndex t
  if j<i then step s t else
    let a := step s (grid i)
    let b := cells i j
    let c := step (grid j) t
    (a.1+c.1+b.1,a.2+c.2+b.2)

theorem middle_sound (s t : ℚ) (hs : 2≤s) (hst : s≤t) (ht : t≤12) :
    q80 (middle s t).1≤(∫ u in (s:ℝ)..(t:ℝ),fbar u) ∧
      (∫ u in (s:ℝ)..(t:ℝ),fbar u)≤q80 (middle s t).2 := by
  let i := ceilIndex s
  let j := cellIndex t
  by_cases hji : j<i
  · simpa only [middle,i,j,if_pos hji] using step_sound s t hs hst
  · have hij : i≤j := Nat.le_of_not_gt hji
    have hsi : s≤grid i := ceilIndex_ge hs (hst.trans ht)
    have hjt : grid j≤t := (cellIndex_geometry (hs.trans hst) ht).2.1
    have ha := step_sound s (grid i) hs hsi
    have hb := cells_sound i j hij
    have hc := step_sound (grid j) t (grid_ge_two j) hjt
    have hab := integral_add (s:ℝ) (grid i:ℝ) (grid j:ℝ)
    have hbc := integral_add (s:ℝ) (grid j:ℝ) (t:ℝ)
    have he : (∫ u in (s:ℝ)..(t:ℝ),fbar u)=
        (∫ u in (s:ℝ)..(grid i:ℝ),fbar u)+
        (∫ u in (grid i:ℝ)..(grid j:ℝ),fbar u)+
        (∫ u in (grid j:ℝ)..(t:ℝ),fbar u) := by
      rw [hab,hbc]
    simp only [middle,show ceilIndex s=i from rfl,show cellIndex t=j from rfl,
      if_neg hji,Prod.fst,Prod.snd,q80_add,he]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

def tailStep (s t : ℚ) : ℤ × ℤ :=
  (⌊(t-s)*(tailPoint.lo:ℚ)⌋,⌈(t-s)*(tailPoint.hi:ℚ)⌉)

theorem tailStep_sound (s t : ℚ) (hs : 12≤s) (hst : s≤t) :
    q80 (tailStep s t).1≤(∫ u in (s:ℝ)..(t:ℝ),fbar u) ∧
      (∫ u in (s:ℝ)..(t:ℝ),fbar u)≤q80 (tailStep s t).2 := by
  have hsR : (12:ℝ)≤(s:ℝ) := by exact_mod_cast hs
  have hstR : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  have hi : IntervalIntegrable fbar volume (s:ℝ) (t:ℝ) :=
    continuous_actualExtendedThirdLowerFactor.intervalIntegrable (s:ℝ) (t:ℝ)
  have hconst (v : ℝ) : IntervalIntegrable (fun _ : ℝ=>v) volume (s:ℝ) (t:ℝ) :=
    continuousOn_const.intervalIntegrable
  have hl := intervalIntegral.integral_mono_on hstR (hconst (q80 tailPoint.lo)) hi
    (fun u hu=>(tailPoint_sound (hsR.trans hu.1)).1)
  have hu := intervalIntegral.integral_mono_on hstR hi (hconst (q80 tailPoint.hi))
    (fun u hu=>(tailPoint_sound (hsR.trans hu.1)).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  have he : lowerIncrement s t tailPoint.lo tailPoint.lo=(tailStep s t).1 := by
    unfold lowerIncrement tailStep
    congr 1
    ring
  have hr := lowerIncrement_sound s t tailPoint.lo tailPoint.lo
  rw [he] at hr
  have hr' : q80 (tailStep s t).1≤((t:ℝ)-(s:ℝ))*q80 tailPoint.lo := by
    nlinarith only [hr]
  refine ⟨hr'.trans hl,hu.trans ?_⟩
  exact upperIncrement_sound s t tailPoint.hi

private theorem interval_eq_primitive_sub (s t : ℝ) :
    (∫ u in s..t,fbar u)=primitive t-primitive s := by
  have h := primitive_add_cell s t
  linarith only [h]

private theorem clip_zero_extension (s t : ℚ) :
    (∫ u in (s:ℝ)..(t:ℝ),fbar u)=
      (∫ u in ((max s 2:ℚ):ℝ)..(t:ℝ),fbar u) := by
  by_cases hs : 2≤s
  · rw [max_eq_left hs]
  · have hs' : s≤2 := le_of_lt (lt_of_not_ge hs)
    have hsR : (s:ℝ)≤2 := by exact_mod_cast hs'
    rw [max_eq_right hs',interval_eq_primitive_sub,interval_eq_primitive_sub,
      primitive_zero_below_two hsR]
    have h2 : primitive ((2:ℚ):ℝ)=0 :=
      primitive_zero_below_two (by norm_num)
    rw [h2]

/-- Exact HybridLocal(256) interval branches, with relative grid indices.
The guarded zero branch is sound for the ordered intervals consumed by
the affine adapter. -/
def interval (s t : ℚ) : ℤ × ℤ :=
  if t≤s ∨ t≤2 then (0,0) else
    let a := max s 2
    if 12≤a then tailStep a t else
      if t≤12 then middle a t else
        ((middle a 12).1+(tailStep 12 t).1,
          (middle a 12).2+(tailStep 12 t).2)

theorem interval_sound (s t : ℚ) (hst : s≤t) :
    q80 (interval s t).1≤(∫ u in (s:ℝ)..(t:ℝ),fbar u) ∧
      (∫ u in (s:ℝ)..(t:ℝ),fbar u)≤q80 (interval s t).2 := by
  by_cases hz : t≤s ∨ t≤2
  · rw [interval,if_pos hz]
    rcases hz with hts | ht2
    · have he : s=t := le_antisymm hst hts
      subst t
      simp [q80]
    · have htR : (t:ℝ)≤2 := by exact_mod_cast ht2
      have hsR : (s:ℝ)≤2 := by exact_mod_cast hst.trans ht2
      rw [interval_eq_primitive_sub,primitive_zero_below_two htR,
        primitive_zero_below_two hsR]
      norm_num [q80]
  · let a : ℚ := max s 2
    have h2t : 2≤t := le_of_lt (lt_of_not_ge (fun h=>hz (Or.inr h)))
    have ha : 2≤a := le_max_right _ _
    have hat : a≤t := max_le hst h2t
    have he := clip_zero_extension s t
    change (∫ u in (s:ℝ)..(t:ℝ),fbar u)=(∫ u in (a:ℝ)..(t:ℝ),fbar u) at he
    by_cases h12a : 12≤a
    · simpa only [interval,if_neg hz,show max s 2=a from rfl,if_pos h12a,he] using
        tailStep_sound a t h12a hat
    · by_cases ht12 : t≤12
      · simpa only [interval,if_neg hz,show max s 2=a from rfl,
          if_neg h12a,if_pos ht12,he] using middle_sound a t ha hat ht12
      · have ha12 : a≤12 := le_of_lt (lt_of_not_ge h12a)
        have h12t : 12≤t := le_of_lt (lt_of_not_ge ht12)
        have hm := middle_sound a 12 ha ha12 le_rfl
        have ht := tailStep_sound 12 t le_rfl h12t
        have hadd := integral_add (a:ℝ) ((12:ℚ):ℝ) (t:ℝ)
        simp only [interval,if_neg hz,show max s 2=a from rfl,
          if_neg h12a,if_neg ht12,Prod.fst,Prod.snd,q80_add,he]
        rw [← hadd]
        exact ⟨add_le_add hm.1 ht.1,add_le_add hm.2 ht.2⟩

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.runFrom_eq_prefix_difference
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.runFrom_zero_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.interval_sound
