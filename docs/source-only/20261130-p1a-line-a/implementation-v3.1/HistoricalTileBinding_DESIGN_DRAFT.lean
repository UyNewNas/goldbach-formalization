import TGeneric

/-! Uncompiled F031 V3.1 design draft.
    No production tile checks; reuse historical proofs and bind all
    future tile checks to the same actual reader. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

def HistoricalTile (tiles : ℕ → Array HistoricNode) (b : ℕ) : Prop :=
  ∀ k, k < 128 → lookup tableArray (idx b k)=lookup (tiles b) k

theorem historicalTile_of_reader
    (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (r : ℕ → HistoricNode)
    (hPrefix : ∀ i, i ≤ 32768+128*(b+1) → lookup tableArray i=r i)
    (hRead : ∀ k, k < 128 → r (idx b k)=lookup (tiles b) k) :
    HistoricalTile tiles b := by
  intro k hk
  exact (hPrefix (idx b k) (by unfold idx; omega)).trans (hRead k hk)

-- Historical blocks 0..71: the previous reader is an opaque parameter.
-- Only the final extendRows constructor is unfolded, never the old prefix.
theorem historicalTile_of_extendRows
    (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (prev : Reader) (rows : Array HistoricNode)
    (hRows : rows=tiles b)
    (hPrefix : PrefixOK (32768+128*(b+1))
      (extendRows (32768+128*b) prev rows)) :
    HistoricalTile tiles b := by
  apply historicalTile_of_reader tiles b
    (extendRows (32768+128*b) prev rows) hPrefix
  intro k hk
  have hn : ¬ idx b k ≤ 32768+128*b := by unfold idx; omega
  have hoff : idx b k-(32768+128*b)-1=k := by unfold idx; omega
  simp only [extendRows,if_neg hn,hoff,lookup,hRows]

-- Historical blocks 72..98: transport an accepted table_i theorem
-- using a checked local literal equality. The same tile is used everywhere.
theorem historicalTile_of_indexFacts
    (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (rows : Array HistoricNode) (hRows : rows=tiles b)
    (hFacts : ∀ k, k < 128 → lookup tableArray (idx b k)=lookup rows k) :
    HistoricalTile tiles b := by
  intro k hk
  exact (hFacts k hk).trans (congrArg (fun a => lookup a k) hRows)

theorem history_cut_agree (tiles : ℕ → Array HistoricNode)
    (h : ∀ b, b < 99 → HistoricalTile tiles b) :
    ∀ i, i ≤ 45440 → lookup tableArray i=tileReader tiles i := by
  intro i hi
  by_cases h0 : i ≤ 32768
  · exact (initial_prefix i h0).trans (reader_initial tiles i h0).symm
  · let b := (i-32769)/128
    let k := (i-32769)%128
    have hb : b < 99 := by dsimp [b]; omega
    have hk : k < 128 := by dsimp [k]; omega
    have he : idx b k=i := by dsimp [idx,b,k]; omega
    have hh := h b hb k hk
    have hr := reader_at tiles b k hk
    exact (by simpa only [he] using hh.trans hr.symm)

-- Each local data module supplies its own literal inputs. This transport
-- requires equality to the actual selected data, not matching hashes.
theorem localCheck_bind (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (cur lag : Array HistoricNode) (p u : HistoricNode)
    (hc : cur=tiles b) (hp : p=prevTail tiles b)
    (hl : lag=lagTile tiles b) (hu : u=lagTail tiles b)
    (h : localCheck b cur p lag u=true) :
    localCheck b (tiles b) (prevTail tiles b) (lagTile tiles b) (lagTail tiles b)=true := by
  simpa only [hc,hp,hl,hu] using h

def TilePass (tiles : ℕ → Array HistoricNode) (b : ℕ) : Prop :=
  localCheck b (tiles b) (prevTail tiles b) (lagTile tiles b) (lagTail tiles b)=true

def TileRangePass (tiles : ℕ → Array HistoricNode) (lo hi : ℕ) : Prop :=
  ∀ b, lo ≤ b → b < hi → TilePass tiles b

theorem range_single (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (h : TilePass tiles b) : TileRangePass tiles b (b+1) := by
  intro j hj hk
  have he : j=b := by omega
  simpa only [he] using h

theorem range_join (tiles : ℕ → Array HistoricNode) (lo mid hi : ℕ)
    (hL : TileRangePass tiles lo mid) (hR : TileRangePass tiles mid hi) :
    TileRangePass tiles lo hi := by
  intro b hlo hhi
  by_cases hm : b < mid
  · exact hL b hlo hm
  · exact hR b (by omega) hhi

-- Local Bool check on independent literal records.
structure TileInput where
  b : ℕ
  cur : Array HistoricNode
  p : HistoricNode
  lag : Array HistoricNode
  u : HistoricNode

def TileInput.check (e : TileInput) : Bool :=
  localCheck e.b e.cur e.p e.lag e.u

def TileInput.Bound (tiles : ℕ → Array HistoricNode) (e : TileInput) : Prop :=
  e.cur=tiles e.b ∧ e.p=prevTail tiles e.b ∧
  e.lag=lagTile tiles e.b ∧ e.u=lagTail tiles e.b

theorem bound_batch_pass (tiles : ℕ → Array HistoricNode)
    (xs : List TileInput) (hCheck : xs.all TileInput.check=true)
    (hBind : ∀ e ∈ xs, TileInput.Bound tiles e)
    (b : ℕ) (hCover : ∃ e ∈ xs, e.b=b) : TilePass tiles b := by
  obtain ⟨e,he,hb⟩ := hCover
  obtain ⟨hc,hp,hl,hu⟩ := hBind e he
  have hh := localCheck_bind tiles e.b e.cur e.lag e.p e.u hc hp hl hu
    ((List.all_eq_true.mp hCheck) e he)
  simpa only [TilePass,hb] using hh

theorem all_table_from_batches (tiles : ℕ → Array HistoricNode)
    (hPast : ∀ b, b < 99 → HistoricalTile tiles b)
    (hNew : TileRangePass tiles 99 1280) :
    ∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i :=
  remaining_tiles_agreement tiles (history_cut_agree tiles hPast) hNew
end F031V31
#print axioms F031V31.historicalTile_of_reader
#print axioms F031V31.history_cut_agree
#print axioms F031V31.localCheck_bind
#print axioms F031V31.range_single
#print axioms F031V31.range_join
#print axioms F031V31.bound_batch_pass
#print axioms F031V31.all_table_from_batches
#print axioms F031V31.historicalTile_of_extendRows
#print axioms F031V31.historicalTile_of_indexFacts
