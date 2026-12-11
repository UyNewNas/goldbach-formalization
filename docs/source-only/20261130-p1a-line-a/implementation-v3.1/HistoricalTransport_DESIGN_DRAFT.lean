import HistoricalTileBinding

/-! Design-only historical transport; isolated from the existing compiled binding. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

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

end F031V31
#print axioms F031V31.historicalTile_of_extendRows
#print axioms F031V31.historicalTile_of_indexFacts
