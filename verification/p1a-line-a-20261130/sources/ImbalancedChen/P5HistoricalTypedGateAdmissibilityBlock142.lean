import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock142
import CheckGateChunk
import CheckGateNext

namespace ImbalancedChen.P5HistoricalTypedGateAdmissibility
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates

private theorem prependVerified (rows : List FifthWireRow) (start count : ℕ)
    (prefixGood : ∀ raw ∈ (rows.drop start).take count, correlatedRawBoxGateCheck 0 raw = true)
    (suffixGood : ∀ raw ∈ rows.drop (start + count), correlatedRawBoxGateCheck 0 raw = true) :
    ∀ raw ∈ rows.drop start, correlatedRawBoxGateCheck 0 raw = true := by
  intro raw hraw
  rw [← List.take_append_drop count (rows.drop start)] at hraw
  rcases List.mem_append.mp hraw with hprefix | hsuffix
  · exact prefixGood raw hprefix
  · exact suffixGood raw (by simpa only [List.drop_drop] using hsuffix)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_160 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 160).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_288 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 288).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_416 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 416).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_544 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 544).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_672 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 672).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_800 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 800).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_928 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 928).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1056 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1056).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1184 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1184).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1312 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1312).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1440 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1440).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1568 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1568).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1696 :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 1696, correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

theorem block142_original_zero_gates :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock142.rows.toList,
      correlatedRawBoxGateCheck 0 raw = true := by
  have tail_1568 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    1568 128 window_1568 window_1696
  have tail_1440 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    1440 128 window_1440 tail_1568
  have tail_1312 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    1312 128 window_1312 tail_1440
  have tail_1184 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    1184 128 window_1184 tail_1312
  have tail_1056 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    1056 128 window_1056 tail_1184
  have tail_928 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    928 128 window_928 tail_1056
  have tail_800 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    800 128 window_800 tail_928
  have tail_672 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    672 128 window_672 tail_800
  have tail_544 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    544 128 window_544 tail_672
  have tail_416 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    416 128 window_416 tail_544
  have tail_288 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    288 128 window_288 tail_416
  have tail_160 := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    160 128 window_160 tail_288
  have hnext := prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList
    32 128 nextGateChunk tail_160
  have hfirst : ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 0).take 32,
      correlatedRawBoxGateCheck 0 raw = true := by
    simpa only [List.drop_zero] using firstGateChunk
  simpa only [List.drop_zero] using
    prependVerified Data.P1HistoricalFifthSavedDataBlock142.rows.toList 0 32 hfirst hnext

end ImbalancedChen.P5HistoricalTypedGateAdmissibility
