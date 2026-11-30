import ImbalancedChen.Part5OriginalU34UpperEndpointCache

/-! Concrete directed upper-factor endpoints in the manuscript range.
The numerical comparisons use the exact integer cache and are replayed
by the kernel; no native computation is an axiom. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open OriginalU2CoupledRecurrenceSourceOnly (upper)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000

private theorem endpoint4_rat :
    fastOrdinaryUpperEndpoint (4:ℚ) ≤ 286805169241/10^12 := by
  decide_cbv

private theorem endpoint5_rat :
    fastOrdinaryUpperEndpoint (5:ℚ) ≤ 281218326700/10^12 := by
  decide_cbv

private theorem endpoint_max_rat :
    fastOrdinaryUpperEndpoint (4583/834:ℚ) ≤ 280855823546/10^12 := by
  decide_cbv

private theorem endpoint55_rat :
    fastOrdinaryUpperEndpoint (11/2:ℚ) ≤ 280854144817/10^12 := by
  decide_cbv

private theorem upper_of_checked (q b : ℚ) (hq : 3 ≤ q) (hhi : q ≤ 11/2)
    (h : fastOrdinaryUpperEndpoint q ≤ b) :
    upper (q:ℝ) ≤ (b:ℝ) :=
  (upper_le_fastOrdinaryUpperEndpoint q hq hhi).trans (by exact_mod_cast h)

theorem upper_four_le : upper 4 ≤ (286805169241:ℝ)/10^12 := by
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using
    upper_of_checked 4 (286805169241/10^12) (by norm_num) (by norm_num) endpoint4_rat

theorem upper_five_le : upper 5 ≤ (281218326700:ℝ)/10^12 := by
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using
    upper_of_checked 5 (281218326700/10^12) (by norm_num) (by norm_num) endpoint5_rat

/-- The maximum ordinary U3/U4 query at the literal lower wall a. -/
theorem upper_at_original_max_le :
    upper (4583/834:ℝ) ≤ (280855823546:ℝ)/10^12 := by
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using
    upper_of_checked (4583/834) (280855823546/10^12)
      (by norm_num) (by norm_num) endpoint_max_rat

theorem upper_eleven_halves_le :
    upper (11/2:ℝ) ≤ (280854144817:ℝ)/10^12 := by
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using
    upper_of_checked (11/2) (280854144817/10^12)
      (by norm_num) (by norm_num) endpoint55_rat

end ImbalancedChen.Part5UpperTables.OriginalU34
