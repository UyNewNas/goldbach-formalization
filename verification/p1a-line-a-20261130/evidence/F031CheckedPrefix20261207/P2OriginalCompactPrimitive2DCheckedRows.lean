import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

/-! Bounded concrete certification of the existing historical Q80 table.
Each block is checked against the literal update and previously certified
rows. No full-table kernel reduction, new recurrence, or assumed data. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows
open P2HistoricSieveTableSemantics
open P2HistoricSieveStateInduction
open P2OriginalCompactPrimitive2DFast

abbrev Reader := ℕ → HistoricNode

private theorem update_congr_prefix (i : ℕ) (a b : Reader)
    (h : ∀ j, j < i → a j=b j) :
    update 16384 i a=update 16384 i b := by
  by_cases hi : i ≤ 2*16384
  · simp only [update,if_pos hi]
  · simp only [update,if_neg hi]
    rw [h (i-1) (by omega),h (i-16384-1) (by omega),h (i-16384) (by omega)]

private theorem state_stable (m n i : ℕ) (hi : i ≤ m) (hmn : m ≤ n) :
    state 16384 n i=state 16384 m i := by
  induction n with
  | zero =>
    have h : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases he : m=n+1
    · subst m
      rfl
    · rw [state_succ,if_neg (by omega : i≠n+1)]
      exact ih (by omega)

private theorem state_agrees (data : Reader) (n : ℕ)
    (h0 : data 0=initial)
    (hstep : ∀ i, 0 < i → i ≤ n → data i=update 16384 i data) :
    ∀ i, i ≤ n → state 16384 n i=data i := by
  induction n with
  | zero =>
    intro i hi
    have he : i=0 := by omega
    subst i
    exact h0.symm
  | succ n ih =>
    intro i hi
    rw [state_succ]
    by_cases he : i=n+1
    · rw [if_pos he, hstep i (by omega) hi]
      subst i
      exact update_congr_prefix _ _ _ (fun j hj => ih
        (fun k hk hn=>hstep k hk (by omega)) j (by omega))
    · rw [if_neg he]
      exact ih (fun k hk hn=>hstep k hk (by omega)) i (by omega)

def PrefixOK (n : ℕ) (data : Reader) : Prop :=
  ∀ i, i ≤ n → lookup tableArray i=data i

theorem initial_prefix : PrefixOK 32768 (fun _=>initial) := by
  intro i hi
  rw [tableArray_lookup]
  unfold table
  rw [state_stable 32768 (12*16384) i hi (by norm_num)]
  exact state_agrees (fun _=>initial) 32768 rfl
    (fun j _ hj=>by simp only [update,if_pos (show j ≤ 2*16384 by omega)]) i hi

/-- Only the three actually used indices (i-1,i-g-1,i-g) enter each update. -/
theorem table_step (i : ℕ) (hi : 0 < i) (hn : i ≤ 196608) :
    lookup tableArray i=update 16384 i (lookup tableArray) := by
  rw [tableArray_lookup]
  unfold table
  calc
    state 16384 (12*16384) i=state 16384 i i :=
      state_stable i (12*16384) i le_rfl (by omega)
    _ = update 16384 i (state 16384 (i-1)) := by
      cases i with
      | zero => omega
      | succ k => rw [state_succ,if_pos rfl,Nat.add_sub_cancel]
    _ = update 16384 i (state 16384 (12*16384)) := by
      apply update_congr_prefix
      intro j hj
      exact (state_stable (i-1) (12*16384) j (by omega) (by omega)).symm

def extendRows (n : ℕ) (prev : Reader) (rows : Array HistoricNode) : Reader :=
  fun i=>if i ≤ n then prev i else rows[i-n-1]?.getD initial

/-- A concrete block is checked by a finite kernel decision against the
unchanged source recurrence. Its proof can be reused by later blocks. -/
def BlockOK (n : ℕ) (prev : Reader) (rows : Array HistoricNode) : Prop :=
  ∀ k : Fin rows.size,
    extendRows n prev rows (n+k.val+1)=
      update 16384 (n+k.val+1) (extendRows n prev rows)

instance (n : ℕ) (prev : Reader) (rows : Array HistoricNode) :
    Decidable (BlockOK n prev rows) := by
  unfold BlockOK
  infer_instance

theorem extendRows_sound (n : ℕ) (prev : Reader) (rows : Array HistoricNode)
    (hp : PrefixOK n prev) (hb : BlockOK n prev rows)
    (hn : n+rows.size ≤ 196608) :
    PrefixOK (n+rows.size) (extendRows n prev rows) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hiMax : i ≤ 196608 := hi.trans hn
    by_cases hle : i ≤ n
    · rw [extendRows,if_pos hle]
      exact hp i hle
    · have hk : i-n-1 < rows.size := by omega
      have hrow := hb ⟨i-n-1,hk⟩
      have he : n+(i-n-1)+1=i := by omega
      dsimp only at hrow
      rw [he] at hrow
      rw [table_step i (by omega) hiMax,hrow]
      apply update_congr_prefix
      intro j hj
      exact ih j hj (by omega)

/-- Exact grid and midpoint queries read at most the two adjacent rows.
This is the existing pointWith interpreter, not a replacement enclosure. -/
private theorem endpoint_congr (a b : Reader) (i : ℕ) (hi : i ≤ 163840)
    (h : a (32768+i)=b (32768+i)) :
    endpointWith a i=endpointWith b i := by
  unfold endpointWith pointWith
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

private theorem midpoint_congr (a b : Reader) (i : ℕ) (hi : i < 163840)
    (h0 : a (32768+i)=b (32768+i))
    (h1 : a (32768+i+1)=b (32768+i+1)) :
    midWith a i=midWith b i := by
  unfold midWith pointWith
  have hz : ¬(65537+2*(i:ℤ)≤2*32768) := by omega
  have hn : ¬(65537+2*(i:ℤ)>12*32768) := by omega
  simp only [if_neg hz,if_neg hn,numerator]
  have hq : queryIndex 16384 (65537+2*(i:ℤ)) 32768=32768+i := by
    unfold queryIndex
    omega
  have hr : queryResidual 16384 (65537+2*(i:ℤ)) 32768=16384 := by
    unfold queryResidual
    omega
  simp only [hq,hr,if_neg (by norm_num : (16384:ℤ)≠0),h0,h1]

private theorem advance_congr (a b : Reader) (i : ℕ) (hi : i < 163840)
    (h0 : a (32768+i)=b (32768+i))
    (h1 : a (32768+i+1)=b (32768+i+1)) (p : ℤ × ℤ) :
    advance a i p=advance b i p := by
  unfold advance
  rw [endpoint_congr a b i hi.le h0,endpoint_congr a b (i+1) (by omega)
      (by simpa only [Nat.add_assoc] using h1),midpoint_congr a b i hi h0 h1]

private theorem run_congr (a b : Reader) (k i : ℕ) (p : ℤ × ℤ)
    (hi : i+k ≤ 163840) (h : ∀ j, j ≤ 32768+i+k → a j=b j) :
    runFrom a k i p=runFrom b k i p := by
  induction k generalizing i p with
  | zero => rfl
  | succ k ih =>
    rw [runFrom,runFrom,advance_congr a b i (by omega)
      (h _ (by omega)) (h _ (by omega))]
    exact ih (i+1) _ (by omega) (fun j hj=>h j (by omega))

private theorem run_add (a : Reader) (m n i : ℕ) (p : ℤ × ℤ) :
    runFrom a (m+n) i p=runFrom a n (i+m) (runFrom a m i p) := by
  induction m generalizing i p with
  | zero => simp only [Nat.zero_add,Nat.add_zero,runFrom]
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega,runFrom,runFrom,ih]
    congr 1
    omega

/-- Replay a prefix block from an already checked exact primitive anchor.
No re-evaluation of the prior prefix or global table is needed. -/
theorem primitive_block_sound (reader : Reader) (i k : ℕ)
    (hi : i+k ≤ 163840) (hrows : PrefixOK (32768+i+k) reader)
    (p : ℤ × ℤ) (hp : fastPrimitive i=p) :
    fastPrimitive (i+k)=runFrom reader k i p := by
  unfold fastPrimitive fastPrimitiveWith at hp ⊢
  rw [run_add, Nat.zero_add,hp]
  exact run_congr _ _ _ _ _ hi hrows

end ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows.initial_prefix
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows.extendRows_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows.primitive_block_sound
