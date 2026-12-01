import ImbalancedChen.P1OriginalFourthQ80Integer

/-!
All blocks consume consecutive entries of the frozen table. Every checked
terminal credit is bound to the next block's initial credit by verification.
-/

namespace ImbalancedChen.P1OriginalFourthQ80Integer

open P1OriginalFourthQ80LogBounds (scale)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)

set_option maxRecDepth 1000000 in
private theorem tableLength : derivativeLowerUnits.length = 8193 := by decide

private theorem verifySuffix {start count : ℕ} {credit next final : ℤ}
    (hcount : start + count ≤ derivativeLowerUnits.length)
    (hblock : verifyRows ((derivativeLowerUnits.drop start).take count) start credit = some next)
    (hrest : verifyRows (derivativeLowerUnits.drop (start + count)) (start + count) next =
      some final) :
    verifyRows (derivativeLowerUnits.drop start) start credit = some final := by
  have hsize : ((derivativeLowerUnits.drop start).take count).length = count := by
    simp only [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  conv_lhs =>
    rw [← List.take_append_drop count (derivativeLowerUnits.drop start)]
  rw [verifyRows_append, hblock, Option.bind_some, hsize]
  simpa only [List.drop_drop, Nat.add_comm] using hrest

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block1024 :
    verifyRows ((derivativeLowerUnits.drop 1024).take 1024) 1024 1225076794416159249727097 =
      some 1265250270909990380757055 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block2048 :
    verifyRows ((derivativeLowerUnits.drop 2048).take 1024) 2048 1265250270909990380757055 =
      some 1320930967795689849872200 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block3072 :
    verifyRows ((derivativeLowerUnits.drop 3072).take 1024) 3072 1320930967795689849872200 =
      some 1386870597884679010517324 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block4096 :
    verifyRows ((derivativeLowerUnits.drop 4096).take 1024) 4096 1386870597884679010517324 =
      some 1459675258892483832925005 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block5120 :
    verifyRows ((derivativeLowerUnits.drop 5120).take 1024) 5120 1459675258892483832925005 =
      some 1537069787939559885161721 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block6144 :
    verifyRows ((derivativeLowerUnits.drop 6144).take 1024) 6144 1537069787939559885161721 =
      some 1617486128239482382239877 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem block7168 :
    verifyRows ((derivativeLowerUnits.drop 7168).take 1024) 7168 1617486128239482382239877 =
      some 1699819945922483007496429 := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem suffix8192 :
    verifyRows (derivativeLowerUnits.drop 8192) 8192 1699819945922483007496429 =
      some 1699901009201384179247941 := by
  decide +kernel

private theorem suffix7168 :
    verifyRows (derivativeLowerUnits.drop 7168) 7168 1617486128239482382239877 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 7168 + 1024 ≤ (8193 : ℕ) by decide)) block7168 suffix8192

private theorem suffix6144 :
    verifyRows (derivativeLowerUnits.drop 6144) 6144 1537069787939559885161721 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 6144 + 1024 ≤ (8193 : ℕ) by decide)) block6144 suffix7168

private theorem suffix5120 :
    verifyRows (derivativeLowerUnits.drop 5120) 5120 1459675258892483832925005 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 5120 + 1024 ≤ (8193 : ℕ) by decide)) block5120 suffix6144

private theorem suffix4096 :
    verifyRows (derivativeLowerUnits.drop 4096) 4096 1386870597884679010517324 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 4096 + 1024 ≤ (8193 : ℕ) by decide)) block4096 suffix5120

private theorem suffix3072 :
    verifyRows (derivativeLowerUnits.drop 3072) 3072 1320930967795689849872200 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 3072 + 1024 ≤ (8193 : ℕ) by decide)) block3072 suffix4096

private theorem suffix2048 :
    verifyRows (derivativeLowerUnits.drop 2048) 2048 1265250270909990380757055 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 2048 + 1024 ≤ (8193 : ℕ) by decide)) block2048 suffix3072

private theorem suffix1024 :
    verifyRows (derivativeLowerUnits.drop 1024) 1024 1225076794416159249727097 =
      some 1699901009201384179247941 :=
  verifySuffix (by simpa only [tableLength] using
    (show 1024 + 1024 ≤ (8193 : ℕ) by decide)) block1024 suffix2048

/-- The original integer recurrence holds on all 8193 stored rows. -/
theorem original_verifiedCredit :
    verifyRows derivativeLowerUnits 0 (scale : ℤ) = some 1699901009201384179247941 := by
  simpa only [List.drop_zero] using
    (verifySuffix (start := 0) (count := 1024)
      (by simpa only [tableLength] using (show 0 + 1024 ≤ (8193 : ℕ) by decide))
      (by simpa only [List.drop_zero] using original_first1024_links) suffix1024)

end ImbalancedChen.P1OriginalFourthQ80Integer
