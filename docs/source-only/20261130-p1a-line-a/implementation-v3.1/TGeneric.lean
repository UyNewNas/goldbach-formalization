import ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31
def idx (b k : ℕ) : ℕ := 32769 + 128*b+k
def tileReader (tiles : ℕ → Array HistoricNode) (i : ℕ) : HistoricNode :=
  if i ≤ 32768 then initial else lookup (tiles ((i-32769)/128)) ((i-32769)%128)
def prevTail (tiles : ℕ → Array HistoricNode) (b : ℕ) : HistoricNode :=
  if b=0 then initial else lookup (tiles (b-1)) 127
def lagTile (tiles : ℕ → Array HistoricNode) (b : ℕ) : Array HistoricNode :=
  if b < 128 then #[] else tiles (b-128)
def lagTail (tiles : ℕ → Array HistoricNode) (b : ℕ) : HistoricNode :=
  if b ≤ 128 then initial else lookup (tiles (b-129)) 127
def prevVal (k : ℕ) (cur : Array HistoricNode) (p : HistoricNode) : HistoricNode :=
  if k=0 then p else lookup cur (k-1)
def lagPrevVal (b k : ℕ) (lag : Array HistoricNode) (u : HistoricNode) : HistoricNode :=
  if b < 128 then initial else if k=0 then u else lookup lag (k-1)
def lagVal (b k : ℕ) (lag : Array HistoricNode) : HistoricNode :=
  if b < 128 then initial else lookup lag k
def triple (i : ℕ) (p u v : HistoricNode) : ℕ → HistoricNode :=
  fun j => if j=i-1 then p else if j=i-16384-1 then u else v
def localStep (b k : ℕ) (cur : Array HistoricNode) (p : HistoricNode)
    (lag : Array HistoricNode) (u : HistoricNode) : HistoricNode :=
  update 16384 (idx b k) (triple (idx b k) (prevVal k cur p) (lagPrevVal b k lag u) (lagVal b k lag))
def localCheck (b : ℕ) (cur : Array HistoricNode) (p : HistoricNode)
    (lag : Array HistoricNode) (u : HistoricNode) : Bool :=
  (decide (cur.size=128) && (if b < 128 then true else decide (lag.size=128))) &&
    (List.range 128).all (fun k => decide (localStep b k cur p lag u=lookup cur k))
theorem update_three_reads (i : ℕ) (r s : ℕ → HistoricNode) (hi : 32768 < i)
    (hp : r (i-1)=s (i-1)) (hu : r (i-16384-1)=s (i-16384-1))
    (hv : r (i-16384)=s (i-16384)) :
    update 16384 i r=update 16384 i s := by
  simp only [update, if_neg (show ¬ i ≤ 2*16384 by omega), hp, hu, hv]
theorem reader_initial (tiles : ℕ → Array HistoricNode) (i : ℕ) (hi : i ≤ 32768) :
    tileReader tiles i=initial := by simp only [tileReader, if_pos hi]
theorem reader_at (tiles : ℕ → Array HistoricNode) (b k : ℕ) (hk : k < 128) :
    tileReader tiles (idx b k)=lookup (tiles b) k := by
  have hn : ¬idx b k ≤ 32768 := by unfold idx; omega
  have hd : (idx b k-32769)/128=b := by unfold idx; omega
  have hm : (idx b k-32769)%128=k := by unfold idx; omega
  simp only [tileReader,if_neg hn,hd,hm]
theorem reader_prev (tiles : ℕ → Array HistoricNode) (b k : ℕ) (hk : k < 128) :
    tileReader tiles (idx b k-1)=prevVal k (tiles b) (prevTail tiles b) := by
  by_cases hz : k=0
  · subst k
    by_cases hb : b=0
    · subst b
      simp [prevVal,prevTail]
      exact reader_initial _ _ (by unfold idx; omega)
    · rw [show idx b 0-1=idx (b-1) 127 by unfold idx; omega, reader_at _ _ _ (by omega)]
      simp [prevVal,prevTail,hb]
  · rw [show idx b k-1=idx b (k-1) by unfold idx; omega,reader_at _ _ _ (by omega)]
    simp only [prevVal,if_neg hz]
theorem reader_lag (tiles : ℕ → Array HistoricNode) (b k : ℕ) (hk : k < 128) :
    tileReader tiles (idx b k-16384)=lagVal b k (lagTile tiles b) := by
  by_cases hb : b < 128
  · simp only [lagVal,if_pos hb]
    exact reader_initial _ _ (by unfold idx; omega)
  · rw [show idx b k-16384=idx (b-128) k by unfold idx; omega,reader_at _ _ _ hk]
    simp only [lagVal,lagTile,if_neg hb]
theorem reader_lag_prev (tiles : ℕ → Array HistoricNode) (b k : ℕ) (hk : k < 128) :
    tileReader tiles (idx b k-16384-1)=lagPrevVal b k (lagTile tiles b) (lagTail tiles b) := by
  by_cases hb : b < 128
  · simp only [lagPrevVal,if_pos hb]
    exact reader_initial _ _ (by unfold idx; omega)
  · by_cases hk0 : k=0
    · subst k
      by_cases he : b ≤ 128
      · simp [lagPrevVal,hb,lagTail,he]
        exact reader_initial _ _ (by unfold idx; omega)
      · rw [show idx b 0-16384-1=idx (b-129) 127 by unfold idx; omega,reader_at _ _ _ (by omega)]
        simp [lagPrevVal,hb,lagTail,he]
    · rw [show idx b k-16384-1=idx (b-128) (k-1) by unfold idx; omega,reader_at _ _ _ (by omega)]
      simp only [lagPrevVal,lagTile,if_neg hb,if_neg hk0]
theorem localCheck_sound (b : ℕ) (cur : Array HistoricNode) (p : HistoricNode)
    (lag : Array HistoricNode) (u : HistoricNode) (h : localCheck b cur p lag u=true)
    (k : ℕ) (hk : k < 128) :
    localStep b k cur p lag u=lookup cur k := by
  simp only [localCheck, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) k (List.mem_range.mpr hk))
private theorem separation (i g : ℕ) (hg : 1 < g) (hi : g < i) :
    i-g ≠ i-1 ∧ i-g ≠ i-g-1 := by omega
theorem tile_sound (tiles : ℕ → Array HistoricNode) (b k : ℕ) (hk : k < 128)
    (h : localCheck b (tiles b) (prevTail tiles b) (lagTile tiles b) (lagTail tiles b)=true) :
    tileReader tiles (idx b k)=update 16384 (idx b k) (tileReader tiles) := by
  have hgt : 32768 < idx b k := by unfold idx; omega
  have hp := reader_prev tiles b k hk
  have hu := reader_lag_prev tiles b k hk
  have hv := reader_lag tiles b k hk
  have he1 : idx b k-16384-1 ≠ idx b k-1 := by omega
  have hsep := separation (idx b k) 16384 (by decide +kernel) (by omega)
  have he2 := hsep.1
  have he3 := hsep.2
  rw [reader_at _ _ _ hk, ← localCheck_sound _ _ _ _ _ h k hk]
  unfold localStep
  apply update_three_reads _ _ _ hgt
  · simp [triple,hp]
  · simp [triple,he1,hu]
  · simp [triple,he2,he3,hv]
theorem table_agreement (r : ℕ → HistoricNode) (c n : ℕ) (hc : 32768 ≤ c)
    (hn : n ≤ 196608)
    (hPast : ∀ i, i ≤ c → lookup tableArray i=r i)
    (hStep : ∀ i, c < i → i ≤ n → r i=update 16384 i r) :
    ∀ i, i ≤ n → lookup tableArray i=r i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hle : i ≤ c
    · exact hPast i hle
    · have hgt : 32768 < i := by omega
      calc
        lookup tableArray i=update 16384 i (lookup tableArray) := table_step i (by omega) (hi.trans hn)
        _=update 16384 i r := update_three_reads i _ _ hgt
          (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
        _=r i := (hStep i (by omega) hi).symm
theorem remaining_tiles_agreement (tiles : ℕ → Array HistoricNode)
    (hPast : ∀ i, i ≤ 45440 → lookup tableArray i=tileReader tiles i)
    (hTiles : ∀ b, 99 ≤ b → b < 1280 →
      localCheck b (tiles b) (prevTail tiles b) (lagTile tiles b) (lagTail tiles b)=true) :
    ∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i := by
  apply table_agreement _ 45440 196608 (by omega) (by omega) hPast
  intro i hi hn
  let b := (i-32769)/128
  let k := (i-32769)%128
  have hb : 99 ≤ b := by dsimp [b]; omega
  have hb' : b < 1280 := by dsimp [b]; omega
  have hk : k < 128 := by dsimp [k]; omega
  have he : idx b k=i := by dsimp [idx,b,k]; omega
  simpa only [he] using tile_sound tiles b k hk (hTiles b hb hb')
end F031V31
#print axioms F031V31.update_three_reads
#print axioms F031V31.reader_initial
#print axioms F031V31.reader_at
#print axioms F031V31.reader_prev
#print axioms F031V31.reader_lag
#print axioms F031V31.reader_lag_prev
#print axioms F031V31.localCheck_sound
#print axioms F031V31.tile_sound
#print axioms F031V31.table_agreement
#print axioms F031V31.remaining_tiles_agreement
