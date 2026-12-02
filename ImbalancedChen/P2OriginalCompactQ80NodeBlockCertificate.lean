import ImbalancedChen.P2OriginalCompactQ80ArrayTable

/-! Exact proof-producing block certificate for the original F031 Q80 recurrence.
All numerical data are checked against the imported original nodeUpdate.
No independent evaluator, saved node axiom, or desired endpoint premise. -/
namespace ImbalancedChen.P2OriginalCompactQ80NodeBlockCertificate
open P2OriginalCompactQ80EncloserSourceOnly

/-- The exact original update arithmetic with its three reader arguments made
explicit. No computed node values are stored in this definition. -/
def nodeFromThree (g i : ℕ) (p l r : Node) : Node :=
  if i ≤ 2*g then initialNode else
  let j := i-g
  let lo := trapLower g j l.hl r.hl
  let hi := trapUpper g j l.hh r.hh
  { ll := max p.ll (p.ll+lo-up scale (6*(g : ℤ)^3))
    lh := p.lh+hi
    hl := if i ≤ 3*g then scale else
      p.hl+trapLower g j l.ll r.ll
    hh := if i ≤ 3*g then scale else
      p.hh+trapUpper g j l.lh r.lh+up scale (12*(g : ℤ)^3) }

/-- Reader factorization is definitional equality for the actual Q80 formula. -/
private theorem nodeUpdate_from_three (g i : Nat) (old : Nat → Node) :
    nodeUpdate g i old =
      nodeFromThree g i (old (i - 1)) (old ((i - g) - 1)) (old (i - g)) := by
  rfl

/-- Increasing-index writes preserve every previously completed index.
The proof does not inspect the four integer fields or evaluate any table. -/
private theorem sourceState_completed_index_stable (g completed remaining i : Nat)
    (hi : i ≤ completed) :
    sourceState g (completed + remaining) i = sourceState g completed i := by
  induction remaining with
  | zero => rfl
  | succ remaining ih =>
      have hne : i ≠ completed + remaining + 1 := by omega
      change (if i = completed + remaining + 1 then
        nodeUpdate g (completed + remaining + 1)
          (sourceState g (completed + remaining))
        else sourceState g (completed + remaining) i) = sourceState g completed i
      rw [if_neg hne]
      exact ih

private theorem sourceState_at_completed (g n i : Nat) (hi : i ≤ n) :
    sourceState g n i = sourceState g i i := by
  have h := sourceState_completed_index_stable g i (n - i) i (Nat.le_refl i)
  have hcount : i + (n - i) = n := by omega
  simpa only [hcount] using h

private theorem sourceState_step (g n : Nat) :
    sourceState g (n + 1) (n + 1) = nodeUpdate g (n + 1) (sourceState g n) := by
  change (if n + 1 = n + 1 then nodeUpdate g (n + 1) (sourceState g n)
    else sourceState g n (n + 1)) = _
  rw [if_pos rfl]

/-- Every reader argument is the value at its own completed step.
The positivity assumption is exactly what makes i-g an earlier index. -/
private theorem source_node_recurrence (g n : Nat) (hg : 0 < g) :
    sourceState g (n + 1) (n + 1) =
      nodeFromThree g (n + 1)
        (sourceState g n n)
        (sourceState g (((n + 1) - g) - 1) (((n + 1) - g) - 1))
        (sourceState g ((n + 1) - g) ((n + 1) - g)) := by
  rw [sourceState_step, nodeUpdate_from_three]
  have hp : (n + 1) - 1 = n := by omega
  rw [hp]
  rw [sourceState_at_completed g n (((n + 1) - g) - 1) (by omega)]
  rw [sourceState_at_completed g n ((n + 1) - g) (by omega)]

/-- Supply only already proved predecessor values. The right side still is the
original update arithmetic, not an observed value or a table literal. -/
private theorem source_node_from_values (g n : Nat) (hg : 0 < g)
    (p l r : Node)
    (hp : sourceState g n n = p)
    (hl : sourceState g (((n + 1) - g) - 1) (((n + 1) - g) - 1) = l)
    (hr : sourceState g ((n + 1) - g) ((n + 1) - g) = r) :
    sourceState g (n + 1) (n + 1) = nodeFromThree g (n + 1) p l r := by
  rw [source_node_recurrence g n hg, hp, hl, hr]

/-- This is the per-node interface for a fresh proof-producing evaluation:
harithmetic is checked separately and then composed by equality transitivity. -/
private theorem source_node_from_checked_step (g n : Nat) (hg : 0 < g)
    (p l r value : Node)
    (hp : sourceState g n n = p)
    (hl : sourceState g (((n + 1) - g) - 1) (((n + 1) - g) - 1) = l)
    (hr : sourceState g ((n + 1) - g) ((n + 1) - g) = r)
    (harithmetic : nodeFromThree g (n + 1) p l r = value) :
    sourceState g (n + 1) (n + 1) = value :=
  (source_node_from_values g n hg p l r hp hl hr).trans harithmetic

/-- The original constant-prefix branch supplies initial-node facts at every
needed index up to 2*g, including zero. -/
private theorem sourceState_constant_prefix (g b : Nat) :
    b ≤ 2 * g → sourceState g b = fun _ => initialNode := by
  induction b with
  | zero =>
      intro _
      rfl
  | succ b ih =>
      intro hb
      have hprevious := ih (by omega)
      funext i
      change (if i = b + 1 then nodeUpdate g (b + 1) (sourceState g b)
        else sourceState g b i) = initialNode
      by_cases hi : i = b + 1
      · rw [if_pos hi]
        simp only [nodeUpdate, if_pos hb]
      · rw [if_neg hi]
        exact congrFun hprevious i

private theorem sourceNode_initial (g i : Nat) (hi : i ≤ 2 * g) :
    sourceState g i i = initialNode :=
  congrFun (sourceState_constant_prefix g i hi) i

/-- Boundary information for nodes in the intended nonconstant Q80 prefix.
No division-by-two index or unproved reader substitution is involved. -/
private theorem predecessor_indices (g i : Nat) (hg : 0 < g) (hi : 2 * g < i) :
    i - 1 < i ∧ (i - g) - 1 < i ∧ i - g < i ∧
      (i - g) - 1 + 1 = i - g := by
  omega

/-- Completed diagonal value; later writes do not affect this index. -/
def completedNode (i : ℕ) : Node := sourceState 16384 i i

theorem completedNode_initial (i : ℕ) (hi : i ≤ 32768) :
    completedNode i = initialNode :=
  sourceNode_initial 16384 i hi

theorem completedNode_step (i : ℕ) (hi : 32768 < i) :
    completedNode i = nodeFromThree 16384 i (completedNode (i-1))
      (completedNode (i-16384-1)) (completedNode (i-16384)) := by
  cases i with
  | zero => omega
  | succ n =>
    simpa only [completedNode,Nat.add_sub_cancel] using
      source_node_recurrence 16384 n (by decide)

theorem sourceTable_of_completed (i : ℕ) (hi : i ≤ 196608) :
    sourceTable i = completedNode i :=
  sourceState_at_completed 16384 (12*16384) i hi

/-- Only four original integer fields are compared. -/
def nodeEqual (a b : Node) : Bool :=
  decide (a.ll=b.ll ∧ a.lh=b.lh ∧ a.hl=b.hl ∧ a.hh=b.hh)

theorem nodeEqual_sound {a b : Node} (h : nodeEqual a b = true) : a = b := by
  have hh := of_decide_eq_true h
  cases a
  cases b
  simp_all [nodeEqual]

/-- The certificate relation names actual completed source indices. -/
def Rows (start : ℕ) : List Node → Prop
  | [] => True
  | v :: vs => completedNode start = v ∧ Rows (start+1) vs

theorem rows_nil (s : ℕ) : Rows s [] := trivial

theorem rows_replicate_initial (s n : ℕ) (h : s+n ≤ 32769) :
    Rows s (List.replicate n initialNode) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact ⟨completedNode_initial s (by omega), ih (s+1) (by omega)⟩

/-- Exact consecutive arithmetic check; the two input lists must have equal
length. The delayed left operand is carried from the preceding delayed row. -/
def checkChain (i : ℕ) (p l : Node) : List Node → List Node → Bool
  | [], [] => true
  | r :: rs, v :: vs =>
    nodeEqual (nodeFromThree 16384 i p l r) v &&
      checkChain (i+1) v r rs vs
  | _, _ => false

/-- An accepted block proves every row, in order, of the imported original
recurrence. Both boundary readers and every delayed row are actual source
values, not a trusted supplied table. -/
theorem checkChain_sound (s : ℕ) (p l : Node) (delayed values : List Node)
    (hs : 32768 < s)
    (hp : completedNode (s-1) = p)
    (hl : completedNode (s-16384-1) = l)
    (hd : Rows (s-16384) delayed)
    (h : checkChain s p l delayed values = true) :
    Rows s values := by
  induction values generalizing s p l delayed with
  | nil => trivial
  | cons v vs ih =>
    cases delayed with
    | nil => simp [checkChain] at h
    | cons r rs =>
      have hd' : completedNode (s-16384) = r ∧ Rows ((s-16384)+1) rs := hd
      have hh : nodeEqual (nodeFromThree 16384 s p l r) v = true ∧
          checkChain (s+1) v r rs vs = true := by
        simpa only [checkChain, Bool.and_eq_true] using h
      have hv : completedNode s = v := by
        rw [completedNode_step s hs,hp,hl,hd'.1]
        exact nodeEqual_sound hh.1
      refine ⟨hv, ih (s+1) v r rs (by omega) ?_ ?_ ?_ hh.2⟩
      · simpa only [Nat.add_sub_cancel] using hv
      · have he : s+1-16384-1 = s-16384 := by omega
        rw [he]
        exact hd'.1
      · have he : s+1-16384 = s-16384+1 := by omega
        rw [he]
        exact hd'.2

theorem rows_at (s : ℕ) (vs : List Node) (h : Rows s vs) (j : ℕ) (v : Node)
    (hv : vs[j]? = some v) : completedNode (s+j) = v := by
  induction vs generalizing s j with
  | nil => simp at hv
  | cons a vs ih =>
    have hh : completedNode s = a ∧ Rows (s+1) vs := h
    cases j with
    | zero =>
      have he : a = v := Option.some.inj hv
      simpa only [Nat.add_zero,he] using hh.1
    | succ j =>
      have hh' := ih (s+1) hh.2 j (by simpa only [List.getElem?_cons_succ] using hv)
      have he : s+1+j = s+j.succ := by omega
      rw [←he]
      exact hh'

/-- Read any certified row through the actual full source table. -/
theorem rows_sourceTable_at (s : ℕ) (vs : List Node) (h : Rows s vs)
    (j : ℕ) (v : Node) (hi : s+j ≤ 196608) (hv : vs[j]? = some v) :
    sourceTable (s+j) = v :=
  (sourceTable_of_completed (s+j) hi).trans (rows_at s vs h j v hv)

/-- Compact storage of nonnegative candidate integers, with 96 bits per field.
No property of the packed data is trusted: checkChain_sound certifies
the decoded node values against the original recurrence. -/
def unpackNode (word : ℕ) : Node :=
  ⟨(word % 0x1000000000000000000000000 : ℕ), ((word / 0x1000000000000000000000000) % 0x1000000000000000000000000 : ℕ),
    ((word / 0x1000000000000000000000000000000000000000000000000) % 0x1000000000000000000000000 : ℕ), ((word / 0x1000000000000000000000000000000000000000000000000000000000000000000000000) % 0x1000000000000000000000000 : ℕ)⟩

def unpackRows : ℕ → ℕ → List Node
  | 0, _ => []
  | n+1, packed => unpackNode (packed % 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ::
      unpackRows n (packed / 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

end ImbalancedChen.P2OriginalCompactQ80NodeBlockCertificate
