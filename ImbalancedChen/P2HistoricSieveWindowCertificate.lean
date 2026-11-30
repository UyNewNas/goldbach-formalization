import ImbalancedChen.P2HistoricSieveBlockCertificate

/-! A linear scan of a block and its two delayed windows, with exactly
the scalar arithmetic of the historical update. -/
namespace ImbalancedChen.P2HistoricSieveWindowCertificate

open P2HistoricSieveTableSemantics P2HistoricSieveBlockCertificate

def step (g i : ℕ) (p x y : HistoricNode) : HistoricNode :=
  if i ≤ 2*g then initial else
  let j := i-g
  let llo := trapLo g j x.hl y.hl
  let lhi := trapHi g j x.hh y.hh
  { ll := max p.ll (p.ll + llo - errL g)
    lh := p.lh + lhi
    hl := if i ≤ 3*g then scale else p.hl + trapLo g j x.ll y.ll
    hh := if i ≤ 3*g then scale else p.hh + trapHi g j x.lh y.lh + errH g }

theorem update_eq_step (g i : ℕ) (f : ℕ → HistoricNode) :
    update g i f = step g i (f (i-1)) (f (i-g-1)) (f (i-g)) := rfl

def readNode (xs : List HistoricNode) (k : ℕ) : HistoricNode :=
  xs[k]?.getD initial

def checkRows (g i : ℕ) (p : HistoricNode) :
    List HistoricNode → List HistoricNode → List HistoricNode → Bool
  | [], [], [] => true
  | v::vs, x::xs, y::ys =>
    decide (v = step g i p x y) && checkRows g (i+1) v vs xs ys
  | _, _, _ => false

theorem checkRows_step {g i : ℕ} {p : HistoricNode} {vs xs ys : List HistoricNode}
    {k : ℕ} (h : checkRows g i p vs xs ys = true) (hk : k < vs.length) :
    readNode vs k =
      step g (i+k) (readNode (p::vs) k) (readNode xs k) (readNode ys k) := by
  induction k generalizing i p vs xs ys with
  | zero =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      cases xs with
      | nil => simp [checkRows] at h
      | cons x xs =>
        cases ys with
        | nil => simp [checkRows] at h
        | cons y ys =>
          simp only [checkRows, Bool.and_eq_true] at h
          have hv := h.1
          simpa [readNode] using (of_decide_eq_true hv : v = step g i p x y)
  | succ k ih =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      cases xs with
      | nil => simp [checkRows] at h
      | cons x xs =>
        cases ys with
        | nil => simp [checkRows] at h
        | cons y ys =>
          simp only [checkRows, Bool.and_eq_true] at h
          have ht := h.2
          have hk' : k < vs.length := by simpa using hk
          have hs := ih ht hk'
          simpa [readNode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

theorem blockNode_at {g b k : ℕ} (bank : ℕ → Array HistoricNode) (hk : k < 64) :
    blockNode g bank (2*g+1+64*b+k) = readNode (bank b).toList k := by
  have h : ¬ 2*g+1+64*b+k ≤ 2*g := by omega
  have he : 2*g+1+64*b+k-(2*g+1) = 64*b+k := by omega
  have hd : (64*b+k)/64 = b := by omega
  have hr : (64*b+k)%64 = k := by omega
  simp [blockNode, readNode, h, he, hd, hr]

/-- For the first strip the two delayed nodes are both initial; no
repeated array indexing of the 64 current values occurs in the checker. -/
def checkFirstStripBlock (g : ℕ) (bank : ℕ → Array HistoricNode) (b : ℕ) : Bool :=
  checkRows g (2*g+1+64*b) (blockNode g bank (2*g+64*b))
    (bank b).toList (List.replicate 64 initial) (List.replicate 64 initial)

theorem checkBlock_of_firstStrip {g b : ℕ} {bank : ℕ → Array HistoricNode}
    (hstrip : 64*(b+1) ≤ g) (hsize : (bank b).size = 64)
    (h : checkFirstStripBlock g bank b = true) :
    checkBlock g bank b = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hk' : k < 64 := List.mem_range.mp hk
  have hlen : k < (bank b).toList.length := by simpa [hsize] using hk'
  have hs := checkRows_step (k := k) h hlen
  have hprev :
      readNode (blockNode g bank (2*g+64*b)::(bank b).toList) k =
        blockNode g bank (2*g+1+64*b+k-1) := by
    cases k with
    | zero =>
      simp [readNode]
    | succ k =>
      have he : 2*g+1+64*b+(k+1)-1 = 2*g+1+64*b+k := by omega
      rw [he, blockNode_at bank (by omega : k < 64)]
      rfl
  have hx : blockNode g bank (2*g+1+64*b+k-g-1) = initial := by
    have hle : 2*g+1+64*b+k-g-1 ≤ 2*g := by omega
    simp [blockNode, hle]
  have hy : blockNode g bank (2*g+1+64*b+k-g) = initial := by
    have hle : 2*g+1+64*b+k-g ≤ 2*g := by omega
    simp [blockNode, hle]
  have hr : readNode (List.replicate 64 initial) k = initial := by
    simp only [readNode, List.getElem?_replicate, if_pos hk', Option.getD_some]
  rw [← blockNode_at (g := g) bank hk', hprev, hr] at hs
  exact decide_eq_true (by rw [update_eq_step, hx, hy]; exact hs)

/-- Local proof of a consecutive run of literal nodes. The starting
node and both delayed windows refer directly to the original table,
not to a large global bank that must be re-evaluated for each row. -/
theorem checkedRows_table {g maximum start : ℕ} {p : HistoricNode}
    {vs xs ys : List HistoricNode} (hg : 0 < g) (hstart : 0 < start)
    (hmax : start + vs.length ≤ maximum*g + 1)
    (hseed : p = table g maximum (start-1))
    (hx : ∀ k < vs.length, readNode xs k = table g maximum (start+k-g-1))
    (hy : ∀ k < vs.length, readNode ys k = table g maximum (start+k-g))
    (hcheck : checkRows g start p vs xs ys = true) :
    ∀ k < vs.length, readNode vs k = table g maximum (start+k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hp : readNode (p::vs) k = table g maximum (start+k-1) := by
      cases k with
      | zero => simpa [readNode] using hseed
      | succ j =>
        have he : start+(j+1)-1 = start+j := by omega
        rw [he]
        exact ih j (by omega) (by omega)
    rw [checkRows_step hcheck hk, hp, hx k hk, hy k hk, ← update_eq_step,
      ← P2HistoricSieveCertifiedPrefix.table_eq_update hg (by omega) (by omega)]

/-- On the first nonconstant strip the delay windows are initial.
Only the immediately preceding certified boundary is needed. -/
theorem firstStripRows_table {g maximum start : ℕ} {p : HistoricNode}
    {vs : List HistoricNode} (hg : 0 < g) (hstart : 0 < start)
    (hmax : start + vs.length ≤ maximum*g + 1)
    (hstrip : start + vs.length ≤ 3*g + 1)
    (hseed : p = table g maximum (start-1))
    (hcheck : checkRows g start p vs (List.replicate vs.length initial)
      (List.replicate vs.length initial) = true) :
    ∀ k < vs.length, readNode vs k = table g maximum (start+k) := by
  apply checkedRows_table hg hstart hmax hseed _ _ hcheck
  · intro k hk
    simp only [readNode, List.getElem?_replicate, if_pos hk, Option.getD_some]
    exact (P2HistoricSieveCertifiedPrefix.table_eq_initial hg (by omega) (by omega)).symm
  · intro k hk
    simp only [readNode, List.getElem?_replicate, if_pos hk, Option.getD_some]
    exact (P2HistoricSieveCertifiedPrefix.table_eq_initial hg (by omega) (by omega)).symm

end ImbalancedChen.P2HistoricSieveWindowCertificate
