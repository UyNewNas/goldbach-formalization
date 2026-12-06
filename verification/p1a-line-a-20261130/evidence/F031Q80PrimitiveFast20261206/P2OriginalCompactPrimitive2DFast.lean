import ImbalancedChen.P2OriginalCompactPrimitive2DTableBridge
import Init.Data.Array.Lemmas

/-! Efficient exact implementation of the existing historical maximum-12
Q80 state and the proved primitive prefix. The scalar recurrence, table
parameters, rounding, and point values are unchanged. -/

namespace ImbalancedChen.P2OriginalCompactPrimitive2DFast

open P2HistoricSieveTableSemantics
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DTableBridge
open Certificates.P2HistoricQ80DefectLookup

def lookup (nodes : Array HistoricNode) (i : ℕ) : HistoricNode :=
  nodes[i]?.getD initial

theorem lookup_push (nodes : Array HistoricNode) (next : HistoricNode) :
    lookup (nodes.push next) =
      fun i => if i = nodes.size then next else lookup nodes i := by
  funext i
  by_cases hi : i = nodes.size <;>
    simp only [lookup, Array.getElem?_push, hi, if_true, if_false, Option.getD_some]

def Represents (g n : ℕ) (nodes : Array HistoricNode) : Prop :=
  nodes.size = n + 1 ∧ lookup nodes = state g n

theorem singleton_represents (g : ℕ) : Represents g 0 #[initial] := by
  constructor
  · rfl
  · funext i
    by_cases hi : i = 0 <;>
      simp only [lookup, Array.getElem?_singleton, hi, if_true, if_false,
        Option.getD_some, Option.getD_none, state] <;> rfl

def appendNode (g : ℕ) (nodes : Array HistoricNode) : Array HistoricNode :=
  nodes.push (update g nodes.size (lookup nodes))

theorem appendNode_represents (g n : ℕ) (nodes : Array HistoricNode)
    (h : Represents g n nodes) : Represents g (n + 1) (appendNode g nodes) := by
  constructor
  · simp only [appendNode, Array.size_push, h.1]
  · unfold appendNode
    rw [lookup_push, h.1, h.2]
    rfl

def buildFrom (g : ℕ) : ℕ → Array HistoricNode → Array HistoricNode
  | 0, nodes => nodes
  | remaining + 1, nodes => buildFrom g remaining (appendNode g nodes)

theorem buildFrom_represents (g remaining n : ℕ) (nodes : Array HistoricNode)
    (h : Represents g n nodes) :
    Represents g (n + remaining) (buildFrom g remaining nodes) := by
  induction remaining generalizing n nodes with
  | zero => simpa only [buildFrom, Nat.add_zero] using h
  | succ remaining ih =>
      rw [show n + (remaining + 1) = (n + 1) + remaining by omega]
      exact ih (n + 1) (appendNode g nodes) (appendNode_represents g n nodes h)

def tableArray : Array HistoricNode := buildFrom 16384 (12*16384) #[initial]

theorem tableArray_lookup : lookup tableArray = table 16384 12 := by
  exact (buildFrom_represents 16384 (12*16384) 0 #[initial]
    (singleton_represents 16384)).2

def pointWith (reader : ℕ → HistoricNode) (a b : ℤ) : I80 :=
  if a ≤ 2*b then ⟨0,0⟩ else
  if a > 12*b then ⟨(reader (12*16384)).ll/12,ceilDiv (reader (12*16384)).hh 12⟩ else
  let p := numerator 16384 a b (fun i => (reader i).ll) (fun i => (reader i).lh)
  ⟨p.lo*b/a,ceilDiv (p.hi*b) a⟩

theorem pointWith_eq (reader : ℕ → HistoricNode) (h : reader = table 16384 12)
    (a b : ℤ) : pointWith reader a b = point 16384 12 a b := by
  rw [h]
  rfl

def endpointWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (32768+(i:ℤ)) 16384).lo

def midWith (reader : ℕ → HistoricNode) (i : ℕ) : ℤ :=
  (pointWith reader (65537+2*(i:ℤ)) 32768).hi

theorem endpointWith_eq (reader : ℕ → HistoricNode) (h : reader = table 16384 12) :
    endpointWith reader = sourceEndpointLo := by
  funext i
  unfold endpointWith sourceEndpointLo
  rw [pointWith_eq reader h]

theorem midWith_eq (reader : ℕ → HistoricNode) (h : reader = table 16384 12) :
    midWith reader = sourceMidHi := by
  funext i
  unfold midWith sourceMidHi
  rw [pointWith_eq reader h]

/-- One direct integer accumulation, exactly the existing floor/ceiling
increments on the original grid of width 1/16384. -/
def advance (reader : ℕ → HistoricNode) (i : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (endpointWith reader i + endpointWith reader (i+1))/32768,
   p.2 + ceilDiv (midWith reader i) 16384)

private theorem grid_diff (i : ℕ) : grid (i+1)-grid i = 1/16384 := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

private theorem lowerInt_eq (i : ℕ) (a b : ℤ) :
    lowerIncrement (grid i) (grid (i+1)) a b = (a+b)/32768 := by
  unfold lowerIncrement
  rw [grid_diff]
  have h : (1/16384:ℚ)*((a:ℚ)+(b:ℚ))/2 = ((a+b:ℤ):ℚ)/32768 := by
    push_cast
    ring
  rw [h]
  simpa using Int.floor_div_cast_of_nonneg (k := ℚ) (by norm_num : (0:ℤ) ≤ 32768) ((a+b:ℤ):ℚ)

private theorem upperInt_eq (i : ℕ) (a : ℤ) :
    upperIncrement (grid i) (grid (i+1)) a = ceilDiv a 16384 := by
  unfold upperIncrement ceilDiv
  rw [grid_diff]
  rw [show (1/16384:ℚ)*(a:ℚ)=(a:ℚ)/16384 by ring]
  have h : ⌊-((a:ℚ)/16384)⌋ = -⌈(a:ℚ)/16384⌉ := Int.floor_neg
  have hd : -((a:ℚ)/16384) = ((-a:ℤ):ℚ)/16384 := by push_cast; ring
  rw [hd] at h
  have hg : ⌊(((-a:ℤ):ℚ)/16384)⌋ = (-a)/16384 := by
    have hh := Int.floor_div_cast_of_nonneg (k := ℚ) (by norm_num : (0:ℤ) ≤ 16384) ((-a:ℤ):ℚ)
    rw [Int.floor_intCast] at hh
    exact hh
  rw [hg] at h
  omega

theorem advance_eq (reader : ℕ → HistoricNode) (i : ℕ) :
    advance reader i (primitivePrefix (endpointWith reader) (midWith reader) i) =
      primitivePrefix (endpointWith reader) (midWith reader) (i+1) := by
  simp only [advance, primitivePrefix, lowerInt_eq, upperInt_eq]

/-- Tail-recursive prefix construction, sharing a fixed table throughout. -/
def runFrom (reader : ℕ → HistoricNode) : ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, _, p => p
  | k+1, i, p => runFrom reader k (i+1) (advance reader i p)

theorem runFrom_eq (reader : ℕ → HistoricNode) (k i : ℕ) :
    runFrom reader k i (primitivePrefix (endpointWith reader) (midWith reader) i) =
      primitivePrefix (endpointWith reader) (midWith reader) (i+k) := by
  induction k generalizing i with
  | zero => simp [runFrom]
  | succ k ih =>
      rw [runFrom, advance_eq, ih]
      congr 1
      omega

def fastPrimitiveWith (nodes : Array HistoricNode) (n : ℕ) : ℤ × ℤ :=
  runFrom (lookup nodes) n 0 (0,0)

def fastPrimitive (n : ℕ) : ℤ × ℤ := fastPrimitiveWith tableArray n

theorem fastPrimitive_eq (n : ℕ) : fastPrimitive n = sourcePrimitive n := by
  unfold fastPrimitive fastPrimitiveWith sourcePrimitive
  have h := runFrom_eq (lookup tableArray) n 0
  simp only [primitivePrefix, Nat.zero_add] at h
  rw [h, endpointWith_eq _ tableArray_lookup, midWith_eq _ tableArray_lookup]

theorem fastPrimitive_sound (n : ℕ) :
    q80 (fastPrimitive n).1 ≤ primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ) ≤ q80 (fastPrimitive n).2 := by
  rw [fastPrimitive_eq]
  exact sourcePrimitive_sound n

end ImbalancedChen.P2OriginalCompactPrimitive2DFast

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFast.tableArray_lookup
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFast.fastPrimitive_eq
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFast.fastPrimitive_sound
