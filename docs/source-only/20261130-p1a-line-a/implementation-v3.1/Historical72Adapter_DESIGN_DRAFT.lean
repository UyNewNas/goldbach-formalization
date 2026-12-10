import HistoricalTileBinding
import Block0071

/-! Uncompiled V3.1 historical data binding design, now grounded in the
recovered original CheckedRows source and the actual Block0000/0007 sources.
All historical objects must be restored and hash-checked, not rebuilt.
This adapter creates no new table recurrence proofs. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

theorem historicalTile_extendRows (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (prev : Reader) (rows : Array HistoricNode)
    (hp : PrefixOK (32768+128*(b+1)) (extendRows (32768+128*b) prev rows))
    (hTile : tiles b=rows) : HistoricalTile tiles b := by
  apply historicalTile_of_reader tiles b (extendRows (32768+128*b) prev rows) hp
  intro k hk
  have hn : ¬ idx b k ≤ 32768+128*b := by unfold idx; omega
  have he : idx b k-(32768+128*b)-1=k := by unfold idx; omega
  simp only [extendRows,if_neg hn,he,hTile,lookup]

-- Reference existing arrays themselves; do not copy 9216 candidate values
-- into new Lean definitions. Frozen candidate identity is checked separately.
def historical72Tiles : ℕ → Array HistoricNode
  | 0 => F031CheckedRows.rows0000
  | 1 => F031CheckedRows.rows0001
  | 2 => F031CheckedRows.rows0002
  | 3 => F031CheckedRows.rows0003
  | 4 => F031CheckedRows.rows0004
  | 5 => F031CheckedRows.rows0005
  | 6 => F031CheckedRows.rows0006
  | 7 => F031CheckedRows.rows0007
  | 8 => F031CheckedRows.rows0008
  | 9 => F031CheckedRows.rows0009
  | 10 => F031CheckedRows.rows0010
  | 11 => F031CheckedRows.rows0011
  | 12 => F031CheckedRows.rows0012
  | 13 => F031CheckedRows.rows0013
  | 14 => F031CheckedRows.rows0014
  | 15 => F031CheckedRows.rows0015
  | 16 => F031CheckedRows.rows0016
  | 17 => F031CheckedRows.rows0017
  | 18 => F031CheckedRows.rows0018
  | 19 => F031CheckedRows.rows0019
  | 20 => F031CheckedRows.rows0020
  | 21 => F031CheckedRows.rows0021
  | 22 => F031CheckedRows.rows0022
  | 23 => F031CheckedRows.rows0023
  | 24 => F031CheckedRows.rows0024
  | 25 => F031CheckedRows.rows0025
  | 26 => F031CheckedRows.rows0026
  | 27 => F031CheckedRows.rows0027
  | 28 => F031CheckedRows.rows0028
  | 29 => F031CheckedRows.rows0029
  | 30 => F031CheckedRows.rows0030
  | 31 => F031CheckedRows.rows0031
  | 32 => F031CheckedRows.rows0032
  | 33 => F031CheckedRows.rows0033
  | 34 => F031CheckedRows.rows0034
  | 35 => F031CheckedRows.rows0035
  | 36 => F031CheckedRows.rows0036
  | 37 => F031CheckedRows.rows0037
  | 38 => F031CheckedRows.rows0038
  | 39 => F031CheckedRows.rows0039
  | 40 => F031CheckedRows.rows0040
  | 41 => F031CheckedRows.rows0041
  | 42 => F031CheckedRows.rows0042
  | 43 => F031CheckedRows.rows0043
  | 44 => F031CheckedRows.rows0044
  | 45 => F031CheckedRows.rows0045
  | 46 => F031CheckedRows.rows0046
  | 47 => F031CheckedRows.rows0047
  | 48 => F031CheckedRows.rows0048
  | 49 => F031CheckedRows.rows0049
  | 50 => F031CheckedRows.rows0050
  | 51 => F031CheckedRows.rows0051
  | 52 => F031CheckedRows.rows0052
  | 53 => F031CheckedRows.rows0053
  | 54 => F031CheckedRows.rows0054
  | 55 => F031CheckedRows.rows0055
  | 56 => F031CheckedRows.rows0056
  | 57 => F031CheckedRows.rows0057
  | 58 => F031CheckedRows.rows0058
  | 59 => F031CheckedRows.rows0059
  | 60 => F031CheckedRows.rows0060
  | 61 => F031CheckedRows.rows0061
  | 62 => F031CheckedRows.rows0062
  | 63 => F031CheckedRows.rows0063
  | 64 => F031CheckedRows.rows0064
  | 65 => F031CheckedRows.rows0065
  | 66 => F031CheckedRows.rows0066
  | 67 => F031CheckedRows.rows0067
  | 68 => F031CheckedRows.rows0068
  | 69 => F031CheckedRows.rows0069
  | 70 => F031CheckedRows.rows0070
  | 71 => F031CheckedRows.rows0071
  | _ => #[]

theorem historical72_group0 (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 0 (fun _ => initial) F031CheckedRows.rows0000 F031CheckedRows.prefix0000 rfl
  · exact historicalTile_extendRows historical72Tiles 1 F031CheckedRows.reader0000 F031CheckedRows.rows0001 F031CheckedRows.prefix0001 rfl
  · exact historicalTile_extendRows historical72Tiles 2 F031CheckedRows.reader0001 F031CheckedRows.rows0002 F031CheckedRows.prefix0002 rfl
  · exact historicalTile_extendRows historical72Tiles 3 F031CheckedRows.reader0002 F031CheckedRows.rows0003 F031CheckedRows.prefix0003 rfl
  · exact historicalTile_extendRows historical72Tiles 4 F031CheckedRows.reader0003 F031CheckedRows.rows0004 F031CheckedRows.prefix0004 rfl
  · exact historicalTile_extendRows historical72Tiles 5 F031CheckedRows.reader0004 F031CheckedRows.rows0005 F031CheckedRows.prefix0005 rfl
  · exact historicalTile_extendRows historical72Tiles 6 F031CheckedRows.reader0005 F031CheckedRows.rows0006 F031CheckedRows.prefix0006 rfl
  · exact historicalTile_extendRows historical72Tiles 7 F031CheckedRows.reader0006 F031CheckedRows.rows0007 F031CheckedRows.prefix0007 rfl

theorem historical72_group1 (b : ℕ) (hlo : 8 ≤ b) (hhi : b < 16) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 8 F031CheckedRows.reader0007 F031CheckedRows.rows0008 F031CheckedRows.prefix0008 rfl
  · exact historicalTile_extendRows historical72Tiles 9 F031CheckedRows.reader0008 F031CheckedRows.rows0009 F031CheckedRows.prefix0009 rfl
  · exact historicalTile_extendRows historical72Tiles 10 F031CheckedRows.reader0009 F031CheckedRows.rows0010 F031CheckedRows.prefix0010 rfl
  · exact historicalTile_extendRows historical72Tiles 11 F031CheckedRows.reader0010 F031CheckedRows.rows0011 F031CheckedRows.prefix0011 rfl
  · exact historicalTile_extendRows historical72Tiles 12 F031CheckedRows.reader0011 F031CheckedRows.rows0012 F031CheckedRows.prefix0012 rfl
  · exact historicalTile_extendRows historical72Tiles 13 F031CheckedRows.reader0012 F031CheckedRows.rows0013 F031CheckedRows.prefix0013 rfl
  · exact historicalTile_extendRows historical72Tiles 14 F031CheckedRows.reader0013 F031CheckedRows.rows0014 F031CheckedRows.prefix0014 rfl
  · exact historicalTile_extendRows historical72Tiles 15 F031CheckedRows.reader0014 F031CheckedRows.rows0015 F031CheckedRows.prefix0015 rfl

theorem historical72_group2 (b : ℕ) (hlo : 16 ≤ b) (hhi : b < 24) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 16 F031CheckedRows.reader0015 F031CheckedRows.rows0016 F031CheckedRows.prefix0016 rfl
  · exact historicalTile_extendRows historical72Tiles 17 F031CheckedRows.reader0016 F031CheckedRows.rows0017 F031CheckedRows.prefix0017 rfl
  · exact historicalTile_extendRows historical72Tiles 18 F031CheckedRows.reader0017 F031CheckedRows.rows0018 F031CheckedRows.prefix0018 rfl
  · exact historicalTile_extendRows historical72Tiles 19 F031CheckedRows.reader0018 F031CheckedRows.rows0019 F031CheckedRows.prefix0019 rfl
  · exact historicalTile_extendRows historical72Tiles 20 F031CheckedRows.reader0019 F031CheckedRows.rows0020 F031CheckedRows.prefix0020 rfl
  · exact historicalTile_extendRows historical72Tiles 21 F031CheckedRows.reader0020 F031CheckedRows.rows0021 F031CheckedRows.prefix0021 rfl
  · exact historicalTile_extendRows historical72Tiles 22 F031CheckedRows.reader0021 F031CheckedRows.rows0022 F031CheckedRows.prefix0022 rfl
  · exact historicalTile_extendRows historical72Tiles 23 F031CheckedRows.reader0022 F031CheckedRows.rows0023 F031CheckedRows.prefix0023 rfl

theorem historical72_group3 (b : ℕ) (hlo : 24 ≤ b) (hhi : b < 32) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 24 F031CheckedRows.reader0023 F031CheckedRows.rows0024 F031CheckedRows.prefix0024 rfl
  · exact historicalTile_extendRows historical72Tiles 25 F031CheckedRows.reader0024 F031CheckedRows.rows0025 F031CheckedRows.prefix0025 rfl
  · exact historicalTile_extendRows historical72Tiles 26 F031CheckedRows.reader0025 F031CheckedRows.rows0026 F031CheckedRows.prefix0026 rfl
  · exact historicalTile_extendRows historical72Tiles 27 F031CheckedRows.reader0026 F031CheckedRows.rows0027 F031CheckedRows.prefix0027 rfl
  · exact historicalTile_extendRows historical72Tiles 28 F031CheckedRows.reader0027 F031CheckedRows.rows0028 F031CheckedRows.prefix0028 rfl
  · exact historicalTile_extendRows historical72Tiles 29 F031CheckedRows.reader0028 F031CheckedRows.rows0029 F031CheckedRows.prefix0029 rfl
  · exact historicalTile_extendRows historical72Tiles 30 F031CheckedRows.reader0029 F031CheckedRows.rows0030 F031CheckedRows.prefix0030 rfl
  · exact historicalTile_extendRows historical72Tiles 31 F031CheckedRows.reader0030 F031CheckedRows.rows0031 F031CheckedRows.prefix0031 rfl

theorem historical72_group4 (b : ℕ) (hlo : 32 ≤ b) (hhi : b < 40) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 32 F031CheckedRows.reader0031 F031CheckedRows.rows0032 F031CheckedRows.prefix0032 rfl
  · exact historicalTile_extendRows historical72Tiles 33 F031CheckedRows.reader0032 F031CheckedRows.rows0033 F031CheckedRows.prefix0033 rfl
  · exact historicalTile_extendRows historical72Tiles 34 F031CheckedRows.reader0033 F031CheckedRows.rows0034 F031CheckedRows.prefix0034 rfl
  · exact historicalTile_extendRows historical72Tiles 35 F031CheckedRows.reader0034 F031CheckedRows.rows0035 F031CheckedRows.prefix0035 rfl
  · exact historicalTile_extendRows historical72Tiles 36 F031CheckedRows.reader0035 F031CheckedRows.rows0036 F031CheckedRows.prefix0036 rfl
  · exact historicalTile_extendRows historical72Tiles 37 F031CheckedRows.reader0036 F031CheckedRows.rows0037 F031CheckedRows.prefix0037 rfl
  · exact historicalTile_extendRows historical72Tiles 38 F031CheckedRows.reader0037 F031CheckedRows.rows0038 F031CheckedRows.prefix0038 rfl
  · exact historicalTile_extendRows historical72Tiles 39 F031CheckedRows.reader0038 F031CheckedRows.rows0039 F031CheckedRows.prefix0039 rfl

theorem historical72_group5 (b : ℕ) (hlo : 40 ≤ b) (hhi : b < 48) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 40 F031CheckedRows.reader0039 F031CheckedRows.rows0040 F031CheckedRows.prefix0040 rfl
  · exact historicalTile_extendRows historical72Tiles 41 F031CheckedRows.reader0040 F031CheckedRows.rows0041 F031CheckedRows.prefix0041 rfl
  · exact historicalTile_extendRows historical72Tiles 42 F031CheckedRows.reader0041 F031CheckedRows.rows0042 F031CheckedRows.prefix0042 rfl
  · exact historicalTile_extendRows historical72Tiles 43 F031CheckedRows.reader0042 F031CheckedRows.rows0043 F031CheckedRows.prefix0043 rfl
  · exact historicalTile_extendRows historical72Tiles 44 F031CheckedRows.reader0043 F031CheckedRows.rows0044 F031CheckedRows.prefix0044 rfl
  · exact historicalTile_extendRows historical72Tiles 45 F031CheckedRows.reader0044 F031CheckedRows.rows0045 F031CheckedRows.prefix0045 rfl
  · exact historicalTile_extendRows historical72Tiles 46 F031CheckedRows.reader0045 F031CheckedRows.rows0046 F031CheckedRows.prefix0046 rfl
  · exact historicalTile_extendRows historical72Tiles 47 F031CheckedRows.reader0046 F031CheckedRows.rows0047 F031CheckedRows.prefix0047 rfl

theorem historical72_group6 (b : ℕ) (hlo : 48 ≤ b) (hhi : b < 56) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 48 F031CheckedRows.reader0047 F031CheckedRows.rows0048 F031CheckedRows.prefix0048 rfl
  · exact historicalTile_extendRows historical72Tiles 49 F031CheckedRows.reader0048 F031CheckedRows.rows0049 F031CheckedRows.prefix0049 rfl
  · exact historicalTile_extendRows historical72Tiles 50 F031CheckedRows.reader0049 F031CheckedRows.rows0050 F031CheckedRows.prefix0050 rfl
  · exact historicalTile_extendRows historical72Tiles 51 F031CheckedRows.reader0050 F031CheckedRows.rows0051 F031CheckedRows.prefix0051 rfl
  · exact historicalTile_extendRows historical72Tiles 52 F031CheckedRows.reader0051 F031CheckedRows.rows0052 F031CheckedRows.prefix0052 rfl
  · exact historicalTile_extendRows historical72Tiles 53 F031CheckedRows.reader0052 F031CheckedRows.rows0053 F031CheckedRows.prefix0053 rfl
  · exact historicalTile_extendRows historical72Tiles 54 F031CheckedRows.reader0053 F031CheckedRows.rows0054 F031CheckedRows.prefix0054 rfl
  · exact historicalTile_extendRows historical72Tiles 55 F031CheckedRows.reader0054 F031CheckedRows.rows0055 F031CheckedRows.prefix0055 rfl

theorem historical72_group7 (b : ℕ) (hlo : 56 ≤ b) (hhi : b < 64) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 56 F031CheckedRows.reader0055 F031CheckedRows.rows0056 F031CheckedRows.prefix0056 rfl
  · exact historicalTile_extendRows historical72Tiles 57 F031CheckedRows.reader0056 F031CheckedRows.rows0057 F031CheckedRows.prefix0057 rfl
  · exact historicalTile_extendRows historical72Tiles 58 F031CheckedRows.reader0057 F031CheckedRows.rows0058 F031CheckedRows.prefix0058 rfl
  · exact historicalTile_extendRows historical72Tiles 59 F031CheckedRows.reader0058 F031CheckedRows.rows0059 F031CheckedRows.prefix0059 rfl
  · exact historicalTile_extendRows historical72Tiles 60 F031CheckedRows.reader0059 F031CheckedRows.rows0060 F031CheckedRows.prefix0060 rfl
  · exact historicalTile_extendRows historical72Tiles 61 F031CheckedRows.reader0060 F031CheckedRows.rows0061 F031CheckedRows.prefix0061 rfl
  · exact historicalTile_extendRows historical72Tiles 62 F031CheckedRows.reader0061 F031CheckedRows.rows0062 F031CheckedRows.prefix0062 rfl
  · exact historicalTile_extendRows historical72Tiles 63 F031CheckedRows.reader0062 F031CheckedRows.rows0063 F031CheckedRows.prefix0063 rfl

theorem historical72_group8 (b : ℕ) (hlo : 64 ≤ b) (hhi : b < 72) :
    HistoricalTile historical72Tiles b := by
  interval_cases b
  · exact historicalTile_extendRows historical72Tiles 64 F031CheckedRows.reader0063 F031CheckedRows.rows0064 F031CheckedRows.prefix0064 rfl
  · exact historicalTile_extendRows historical72Tiles 65 F031CheckedRows.reader0064 F031CheckedRows.rows0065 F031CheckedRows.prefix0065 rfl
  · exact historicalTile_extendRows historical72Tiles 66 F031CheckedRows.reader0065 F031CheckedRows.rows0066 F031CheckedRows.prefix0066 rfl
  · exact historicalTile_extendRows historical72Tiles 67 F031CheckedRows.reader0066 F031CheckedRows.rows0067 F031CheckedRows.prefix0067 rfl
  · exact historicalTile_extendRows historical72Tiles 68 F031CheckedRows.reader0067 F031CheckedRows.rows0068 F031CheckedRows.prefix0068 rfl
  · exact historicalTile_extendRows historical72Tiles 69 F031CheckedRows.reader0068 F031CheckedRows.rows0069 F031CheckedRows.prefix0069 rfl
  · exact historicalTile_extendRows historical72Tiles 70 F031CheckedRows.reader0069 F031CheckedRows.rows0070 F031CheckedRows.prefix0070 rfl
  · exact historicalTile_extendRows historical72Tiles 71 F031CheckedRows.reader0070 F031CheckedRows.rows0071 F031CheckedRows.prefix0071 rfl

theorem historical72_all (b : ℕ) (hb : b < 72) :
    HistoricalTile historical72Tiles b := by
  by_cases h0 : b < 8
  · exact historical72_group0 b (by omega) h0
  ·
    by_cases h1 : b < 16
    · exact historical72_group1 b (by omega) h1
    ·
      by_cases h2 : b < 24
      · exact historical72_group2 b (by omega) h2
      ·
        by_cases h3 : b < 32
        · exact historical72_group3 b (by omega) h3
        ·
          by_cases h4 : b < 40
          · exact historical72_group4 b (by omega) h4
          ·
            by_cases h5 : b < 48
            · exact historical72_group5 b (by omega) h5
            ·
              by_cases h6 : b < 56
              · exact historical72_group6 b (by omega) h6
              ·
                by_cases h7 : b < 64
                · exact historical72_group7 b (by omega) h7
                ·
                  exact historical72_group8 b (by omega) hb

-- New global reader chooses these exact old arrays for b<72.
theorem historical72_transport (tiles : ℕ → Array HistoricNode)
    (h : ∀ b, b < 72 → tiles b=historical72Tiles b)
    (b : ℕ) (hb : b < 72) : HistoricalTile tiles b := by
  intro k hk
  rw [h b hb]
  exact historical72_all b hb k hk

end F031V31
#print axioms F031V31.historicalTile_extendRows
#print axioms F031V31.historical72_group0
#print axioms F031V31.historical72_group1
#print axioms F031V31.historical72_group2
#print axioms F031V31.historical72_group3
#print axioms F031V31.historical72_group4
#print axioms F031V31.historical72_group5
#print axioms F031V31.historical72_group6
#print axioms F031V31.historical72_group7
#print axioms F031V31.historical72_group8
#print axioms F031V31.historical72_all
#print axioms F031V31.historical72_transport
