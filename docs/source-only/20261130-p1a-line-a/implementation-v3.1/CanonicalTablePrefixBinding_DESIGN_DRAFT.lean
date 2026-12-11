import PrefixLocalAdvance

/-! F031 V3.1 validation-only design. UNCOMPILED.
One local 129-point prefix window for each 128-step tile. Global readers
are used symbolically in the proofs, never evaluated in local arithmetic
checks. No new per-index theorem or production data. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

def prefixTileRead (A : ℕ → Array Pair) (b k : ℕ) : Pair :=
  ((A b)[k]?).getD (0,0)

def prefixReader (A : ℕ → Array Pair) (n : ℕ) : Pair :=
  if n=163840 then prefixTileRead A 1279 128
  else prefixTileRead A (n/128) (n%128)

def PrefixBoundary (A : ℕ → Array Pair) (b : ℕ) : Prop :=
  prefixTileRead A b 128=prefixTileRead A (b+1) 0

theorem prefixReader_tile (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (b k : ℕ) (hb : b < 1280) (hk : k ≤ 128) :
    prefixReader A (128*b+k)=prefixTileRead A b k := by
  by_cases he : k=128
  · subst k
    by_cases hf : b=1279
    · subst b
      rfl
    · have hb' : b+1 < 1280 := by omega
      have hn : 128*b+128≠163840 := by omega
      have hd : (128*b+128)/128=b+1 := by omega
      have hm : (128*b+128)%128=0 := by omega
      simpa only [prefixReader,if_neg hn,hd,hm,PrefixBoundary] using (hJoin b hb').symm
  · have hn : 128*b+k≠163840 := by omega
    have hd : (128*b+k)/128=b := by omega
    have hm : (128*b+k)%128=k := by omega
    simp only [prefixReader,if_neg hn,hd,hm]

-- The exact raw-point footprint is the previous table endpoint and the
-- current 128 rows. Any extra lookup returns none, never a guessed value.
def prefixWindow (b : ℕ) (cur : Array HistoricNode)
    (prev : HistoricNode) (i : ℕ) : Option HistoricNode :=
  if i=32768+128*b then some prev
  else if 32768+128*b < i ∧ i ≤ 32768+128*(b+1) then
    cur[i-(32768+128*b)-1]?
  else none

theorem prefixWindow_sound (tiles : ℕ → Array HistoricNode)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i)
    (b : ℕ) (hb : b < 1280)
    (cur : Array HistoricNode) (prev : HistoricNode)
    (hc : cur=tiles b) (hp : prev=prevTail tiles b) :
    TableSound (prefixWindow b cur prev) := by
  intro i v hv
  by_cases he : i=32768+128*b
  · have hv' : prev=v := by simpa only [prefixWindow,if_pos he,Option.some.injEq] using hv
    have hr := reader_prev tiles b 0 (by omega)
    have hi : idx b 0-1=i := by unfold idx; omega
    rw [hi] at hr
    exact (hT i (by omega)).trans (hr.trans (hp.symm.trans hv'))
  · by_cases hi : 32768+128*b < i ∧ i ≤ 32768+128*(b+1)
    · let k := i-(32768+128*b)-1
      have hk : k < 128 := by dsimp [k]; omega
      have hidx : idx b k=i := by unfold idx; dsimp [k]; omega
      have hr := reader_at tiles b k hk
      rw [hidx] at hr
      have hsome : cur[k]?=some v := by
        simpa only [prefixWindow,if_neg he,if_pos hi,k] using hv
      have hv' : lookup cur k=v := by simp [lookup,hsome]
      exact (hT i (by omega)).trans (hr.trans ((congrArg (fun a => lookup a k) hc.symm).trans hv'))
    · simp [prefixWindow,he,hi] at hv

-- A local check uses only the two literal arrays and one previous node.
-- Boundary equality and canonical binding are separate obligations.
def localPrefixCheck (b : ℕ) (cur : Array HistoricNode) (prev : HistoricNode)
    (u : Array Pair) : Bool :=
  (decide (cur.size=128) && decide (u.size=129)) &&
  (List.range 128).all (fun k =>
    pairCheck (prefixStepO (prefixWindow b cur prev) (128*b+k)
      (u[k]?.getD (0,0))) (u[k+1]?.getD (0,0)))

theorem localPrefixCheck_step (b : ℕ) (cur : Array HistoricNode)
    (prev : HistoricNode) (u : Array Pair)
    (ht : TableSound (prefixWindow b cur prev))
    (hc : localPrefixCheck b cur prev u=true)
    (k : ℕ) (hk : k < 128) :
    advance (lookup tableArray) (128*b+k) (u[k]?.getD (0,0)) =
      u[k+1]?.getD (0,0) := by
  simp only [localPrefixCheck, Bool.and_eq_true] at hc
  have hAll := hc.2
  exact prefixStepO_sound _ ht _ _ _
    (pairCheck_sound _ _ ((List.all_eq_true.mp hAll) k (List.mem_range.mpr hk)))

theorem prefixTile_range (tiles : ℕ → Array HistoricNode)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i)
    (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (b : ℕ) (hb : b < 1280)
    (cur : Array HistoricNode) (prev : HistoricNode) (u : Array Pair)
    (hc : cur=tiles b) (hp : prev=prevTail tiles b) (hu : u=A b)
    (hCheck : localPrefixCheck b cur prev u=true) :
    PrefixRangePass (lookup tableArray) (prefixReader A) (128*b) (128*b+128) := by
  intro n hn hlo
  let k := n-128*b
  have hk : k < 128 := by dsimp [k]; omega
  have he : 128*b+k=n := by dsimp [k]; omega
  have he' : 128*b+(k+1)=n+1 := by omega
  have hBefore := prefixReader_tile A hJoin b k hb (by omega)
  have hAfter := prefixReader_tile A hJoin b (k+1) hb (by omega)
  rw [he] at hBefore
  rw [he'] at hAfter
  have hs := localPrefixCheck_step b cur prev u
    (prefixWindow_sound tiles hT b hb cur prev hc hp) hCheck k hk
  rw [he,hu] at hs
  rw [hBefore,hAfter]
  exact hs.symm

theorem prefixAll_ranges (A : ℕ → Array Pair)
    (h : ∀ b, b < 1280 →
      PrefixRangePass (lookup tableArray) (prefixReader A) (128*b) (128*b+128)) :
    PrefixRangePass (lookup tableArray) (prefixReader A) 0 163840 := by
  intro n _ hn
  let b := n/128
  have hb : b < 1280 := by dsimp [b]; omega
  exact h b hb n (by dsimp [b]; omega) (by dsimp [b]; omega)

theorem prefixAll_agreement (A : ℕ → Array Pair)
    (h0 : prefixTileRead A 0 0=(0,0))
    (h : ∀ b, b < 1280 →
      PrefixRangePass (lookup tableArray) (prefixReader A) (128*b) (128*b+128)) :
    ∀ n, n ≤ 163840 → fastPrimitive n=prefixReader A n := by
  apply prefixFromCheckedRanges
  · simpa only [prefixReader,show (0:ℕ)≠163840 by decide,if_false,
      Nat.zero_div,Nat.zero_mod] using h0
  · exact prefixAll_ranges A h

-- Final table and prefix suppliers preserve the same canonical arrays.
theorem tablePrefix_agreement
    (tiles : ℕ → Array HistoricNode) (A : ℕ → Array Pair)
    (hPast : ∀ b, b < 99 → HistoricalTile tiles b)
    (hNew : TileRangePass tiles 99 1280)
    (h0 : prefixTileRead A 0 0=(0,0))
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (hLocal : ∀ b, b < 1280 →
      localPrefixCheck b (tiles b) (prevTail tiles b) (A b)=true) :
    (∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i) ∧
    (∀ n, n ≤ 163840 → fastPrimitive n=prefixReader A n) := by
  have hT := all_table_from_batches tiles hPast hNew
  refine ⟨hT,prefixAll_agreement A h0 ?_⟩
  intro b hb
  exact prefixTile_range tiles hT A hJoin b hb
    (tiles b) (prevTail tiles b) (A b) rfl rfl rfl (hLocal b hb)

end F031V31
#print axioms F031V31.prefixReader_tile
#print axioms F031V31.prefixWindow_sound
#print axioms F031V31.localPrefixCheck_step
#print axioms F031V31.prefixTile_range
#print axioms F031V31.prefixAll_ranges
#print axioms F031V31.prefixAll_agreement
#print axioms F031V31.tablePrefix_agreement
