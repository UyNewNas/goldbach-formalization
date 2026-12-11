import CanonicalTablePrefixBinding

/-! Validation-only design. No concrete production blocks or acceptance.
All finite local proofs are separated from canonical-reader transport. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

def NatRange (P : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ b, lo ≤ b → b < hi → P b

theorem natRange_one (P : ℕ → Prop) (b : ℕ) (h : P b) :
    NatRange P b (b+1) := by
  intro j hj hk
  have he : j=b := by omega
  simpa only [he] using h

theorem natRange_join (P : ℕ → Prop) (lo mid hi : ℕ)
    (hL : NatRange P lo mid) (hR : NatRange P mid hi) :
    NatRange P lo hi := by
  intro b hlo hhi
  by_cases hm : b < mid
  · exact hL b hlo hm
  · exact hR b (by omega) hhi

def PrefixLocalPass (tiles : ℕ → Array HistoricNode)
    (A : ℕ → Array Pair) (b : ℕ) : Prop :=
  localPrefixCheck b (tiles b) (prevTail tiles b) (A b)=true

theorem prefixLocal_bind (tiles : ℕ → Array HistoricNode)
    (A : ℕ → Array Pair) (b : ℕ)
    (cur : Array HistoricNode) (prev : HistoricNode) (u : Array Pair)
    (hc : cur=tiles b) (hp : prev=prevTail tiles b) (hu : u=A b)
    (h : localPrefixCheck b cur prev u=true) :
    PrefixLocalPass tiles A b := by
  simpa only [PrefixLocalPass,hc,hp,hu] using h

theorem prefixBoundary_bind (A : ℕ → Array Pair) (b : ℕ)
    (u v : Array Pair) (hu : u=A b) (hv : v=A (b+1))
    (h : u[128]?.getD (0,0)=v[0]?.getD (0,0)) :
    PrefixBoundary A b := by
  simpa only [PrefixBoundary,prefixTileRead,hu,hv] using h

theorem tablePrefix_from_ranges
    (tiles : ℕ → Array HistoricNode) (A : ℕ → Array Pair)
    (hPast : NatRange (HistoricalTile tiles) 0 99)
    (hNew : NatRange (TilePass tiles) 99 1280)
    (h0 : prefixTileRead A 0 0=(0,0))
    (hJoin : NatRange (PrefixBoundary A) 0 1279)
    (hLocal : NatRange (PrefixLocalPass tiles A) 0 1280) :
    (∀ i, i ≤ 196608 → lookup tableArray i=tileReader tiles i) ∧
    (∀ n, n ≤ 163840 → fastPrimitive n=prefixReader A n) := by
  apply tablePrefix_agreement tiles A
  · intro b hb
    exact hPast b (Nat.zero_le b) hb
  · exact hNew
  · exact h0
  · intro b hb
    exact hJoin b (Nat.zero_le b) (by omega)
  · intro b hb
    exact hLocal b (Nat.zero_le b) hb

theorem tableRead_bind (tiles : ℕ → Array HistoricNode)
    (b k i : ℕ) (cur : Array HistoricNode) (v : HistoricNode)
    (hk : k < 128) (he : idx b k=i) (hc : cur=tiles b)
    (hv : lookup cur k=v) :
    tileReader tiles i=v := by
  rw [← he,reader_at tiles b k hk,← hc]
  exact hv

theorem prefixRead_bind (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (b k n : ℕ) (u : Array Pair) (v : Pair)
    (hb : b < 1280) (hk : k ≤ 128) (he : 128*b+k=n)
    (hu : u=A b) (hv : u[k]?.getD (0,0)=v) :
    prefixReader A n=v := by
  rw [← he,prefixReader_tile A hJoin b k hb hk]
  simpa only [prefixTileRead,← hu] using hv

end F031V31
#print axioms F031V31.natRange_one
#print axioms F031V31.natRange_join
#print axioms F031V31.prefixLocal_bind
#print axioms F031V31.prefixBoundary_bind
#print axioms F031V31.tablePrefix_from_ranges
#print axioms F031V31.tableRead_bind
#print axioms F031V31.prefixRead_bind
