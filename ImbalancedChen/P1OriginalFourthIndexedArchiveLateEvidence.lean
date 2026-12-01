import ImbalancedChen.P1OriginalFourthIndexedArchive

namespace ImbalancedChen.P1OriginalFourthIndexedArchive

/-- This actual row starts 247 bytes into a 256-byte packed leaf, so its
seventeen bytes lie in two different leaves. -/
theorem deep_crossing_row_bytes :
    archiveBlockBytesIndexed 1258887 1 =
      [0, 111, 128, 107, 0, 72, 0, 49, 0, 112, 0, 108, 0, 73, 128, 49, 10] := by decide

/-- The indexed window reaches the final record of the tracked file. -/
theorem final_row_bytes :
    archiveBlockBytesIndexed 3699126 1 =
      [0, 154, 0, 122, 0, 66, 0, 33, 128, 154, 0, 123, 128, 66, 128, 33, 10] := by decide

end ImbalancedChen.P1OriginalFourthIndexedArchive
