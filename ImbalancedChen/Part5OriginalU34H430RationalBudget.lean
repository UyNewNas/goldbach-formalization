import Mathlib.Tactic
/-! Strict exact numerical comparison of 219 source appearances after
9-term lower rounding at scale 10^45. This theorem checks only the rational
ledger arithmetic, not the analytic integral partition or h34 count. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
theorem h430_219_rational_lower_gt_original_saving :
    (4 : ℝ) * ((1332969598935451086936362257 / 1298074214633706907132624082305024 : ℝ) +
      (282218209595396890358020075 / 1298074214633706907132624082305024 : ℝ)) <
    ((4977181706014011833704226595829151153034 : ℝ) / (10 ^ 45 : ℝ)) := by
  norm_num

theorem h430_219_rational_lower_decomposes :
    ((4977181706014011833704226595829151153034 : ℝ) / (10 ^ 45 : ℝ)) =
    ((2 * (10714937921194803592502135540890472747 : ℝ) + (358651189253144802492169261439846418113 : ℝ) +
      (109171097299715740613475508159012987334 : ℝ) + (4487929543618761683413577555148510802093 : ℝ)) / (10 ^ 45 : ℝ)) := by
  norm_num
end ImbalancedChen.Part5UpperTables.OriginalU34
