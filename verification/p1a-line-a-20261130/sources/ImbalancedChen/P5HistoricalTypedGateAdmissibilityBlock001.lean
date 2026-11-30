import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock001
import ImbalancedChen.P5HistoricalZeroGateIntegerBridge
import ImbalancedChen.P5HistoricalTypedGateAdmissibilityBlock001First128

namespace ImbalancedChen.P5HistoricalTypedGateAdmissibility
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates
open P5HistoricalZeroGateIntegerBridge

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
private theorem window_128 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 128).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 128).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_256 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 256).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 256).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_384 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 384).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 384).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_512 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 512).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 512).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_640 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 640).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 640).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_768 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 768).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 768).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_896 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 896).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 896).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1024 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1024).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1024).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1152 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1152).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1152).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1280 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1280).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1280).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1408 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1408).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1408).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1536 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1536).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1536).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1664 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1664).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1664).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1792 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1792).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1792).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem window_1920 :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1920).take 128, correlatedRawBoxGateCheck 0 raw = true := by
  have hall : ((Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 1920).take 128).all (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  exact (integerZeroGateRows_iff raw).mp (of_decide_eq_true (List.all_eq_true.mp hall raw hraw))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem source_length : Data.P1HistoricalFifthSavedDataBlock001.rows.toList.length = 2048 := by
  decide +kernel

private theorem tail_2048 :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 2048, correlatedRawBoxGateCheck 0 raw = true := by
  intro raw hraw
  have hnil : Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 2048 = [] :=
    List.drop_eq_nil_of_le source_length.le
  rw [hnil] at hraw
  exact (List.not_mem_nil hraw).elim

theorem block001_original_zero_gates :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock001.rows.toList,
      correlatedRawBoxGateCheck 0 raw = true := by
  have tail_1920 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1920 128 window_1920 tail_2048
  have tail_1792 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1792 128 window_1792 tail_1920
  have tail_1664 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1664 128 window_1664 tail_1792
  have tail_1536 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1536 128 window_1536 tail_1664
  have tail_1408 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1408 128 window_1408 tail_1536
  have tail_1280 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1280 128 window_1280 tail_1408
  have tail_1152 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1152 128 window_1152 tail_1280
  have tail_1024 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    1024 128 window_1024 tail_1152
  have tail_896 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    896 128 window_896 tail_1024
  have tail_768 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    768 128 window_768 tail_896
  have tail_640 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    640 128 window_640 tail_768
  have tail_512 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    512 128 window_512 tail_640
  have tail_384 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    384 128 window_384 tail_512
  have tail_256 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    256 128 window_256 tail_384
  have tail_128 := prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList
    128 128 window_128 tail_256
  have hfirst : ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.drop 0).take 128,
      correlatedRawBoxGateCheck 0 raw = true := by
    simpa only [List.drop_zero] using block001_first128_original_zero_gates
  simpa only [List.drop_zero] using
    prependVerified Data.P1HistoricalFifthSavedDataBlock001.rows.toList 0 128 hfirst tail_128

end ImbalancedChen.P5HistoricalTypedGateAdmissibility
