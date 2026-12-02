import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0624To0639
import ImbalancedChen.P2OriginalCompactQ80NumericDIntegerSeven

/-! Complete original Q80 initialization guards. All five remaining integer
anchors are read through certified rows of the actual source recurrence.
This file certifies tableAssertions only; the compact integral total is separate. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes

theorem dInteger_eight_exact : dInteger 8 = 132988262921462086 := by
  rw [dInteger, show (8*16384 : ℕ) = 131072 by decide, sourceTable_131072]
  rfl

theorem dInteger_eight_positive : 0 < dInteger 8 := by
  rw [dInteger_eight_exact]
  decide

theorem dInteger_nine_exact : dInteger 9 = 5235804480418179 := by
  rw [dInteger, show (9*16384 : ℕ) = 147456 by decide, sourceTable_147456]
  rfl

theorem dInteger_nine_positive : 0 < dInteger 9 := by
  rw [dInteger_nine_exact]
  decide

theorem dInteger_ten_exact : dInteger 10 = 1075920216300136 := by
  rw [dInteger, show (10*16384 : ℕ) = 163840 by decide, sourceTable_163840]
  rfl

theorem dInteger_ten_positive : 0 < dInteger 10 := by
  rw [dInteger_ten_exact]
  decide

theorem dInteger_eleven_exact : dInteger 11 = 1008673411681130 := by
  rw [dInteger, show (11*16384 : ℕ) = 180224 by decide, sourceTable_180224]
  rfl

theorem dInteger_eleven_positive : 0 < dInteger 11 := by
  rw [dInteger_eleven_exact]
  decide

theorem dInteger_twelve_exact : dInteger 12 = 1053377669279428 := by
  rw [dInteger, show (12*16384 : ℕ) = 196608 by decide, sourceTable_196608]
  rfl

theorem dInteger_twelve_positive : 0 < dInteger 12 := by
  rw [dInteger_twelve_exact]
  decide

/-- All fourteen literal original initialization checks are discharged. -/
theorem tableAssertions_verified : tableAssertions = true := by
  unfold tableAssertions
  simp only [Bool.and_eq_true]
  constructor
  · change ([3,4,5,6,7,8,9,10,11,12] : List ℕ).all
      (fun s => decide (0 < dInteger s)) = true
    simp only [List.all_cons, List.all_nil, dInteger_three_exact,
      dInteger_four_exact, dInteger_five_exact, dInteger_six_exact,
      dInteger_seven_exact, dInteger_eight_exact, dInteger_nine_exact,
      dInteger_ten_exact, dInteger_eleven_exact, dInteger_twelve_exact]
    decide
  · have h3 := point_three_guard
    have h4 := point_four_guard
    simp only [div_one] at h3 h4
    simp only [List.all_cons, List.all_nil]
    rw [point_five_halves_guard, h3, point_seven_halves_guard, h4]
    rfl

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
