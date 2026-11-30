import ImbalancedChen.Part5OriginalU34H430GainCell
import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.Part5OriginalU34H430LogInterval
import Mathlib.Tactic

/-! One verified interface for every strictly open, affine, H248/H430
original cell. It preserves the exact real integral, original integer
numerators, and rational logarithm arguments, without asserting the
unproved 219-cell final numerical certificate or causal counting. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)

theorem affine_open_cell_gain_integral
    (r : ℝ → ℝ) (α β l u : ℝ) (i : Fin 200)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u)
    (hRl : 0 < α + β*l) (hRu : 0 < α + β*u)
    (hAffine : ∀ t ∈ Ioo l u, r t = α + β*t)
    (hCell : ∀ t ∈ Ioo l u,
      r t / a ∈ Ioo (floorGrid i.val) (floorGrid (i.val+1)))
    (hRange : ∀ t ∈ Ioo l u, r t / a ∈ Icc (1:ℝ) 5)
    (hClamp : ∀ t ∈ Ioo l u, (2:ℝ) ≤ r t / a) :
    (∫ t in l..u, branchTableGain r t) =
      (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
        (4 / α) * Real.log ((u * (α + β*l)) / (l * (α + β*u))) := by
  have hpoint (t : ℝ) (ht : t ∈ Ioo l u) :
      branchTableGain r t =
      (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
        (4 / ((α + β*t) * t)) := by
    rw [branchTableGain_eq_literal_open_cell r t i (hRange t ht)
      (hCell t ht) (hClamp t ht), branchWeight, hAffine t ht]
  calc
    (∫ t in l..u, branchTableGain r t) =
        ∫ t in Ioo l u, branchTableGain r t := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo l u,
        (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
          (4 / ((α + β*t)*t)) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          exact hpoint t ht
    _ = (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
        (∫ t in Ioo l u, 4 / ((α + β*t)*t)) := by
          rw [integral_const_mul]
    _ = (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
        (∫ t in l..u, 4 / ((α + β*t)*t)) := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [affine_weight_interval_integral_log_ratio hα hl hlu hRl hRu]; ring

theorem log_ratio_one_term_lower {R : ℝ} (hR : 1 < R) :
    2 * ((R-1)/(R+1)) ≤ Real.log R := by
  have h := (log_enclosed_by_odd_series hR 1).1
  norm_num [Finset.sum_range_one] at h
  change 2 * ((R-1)/(R+1)) ≤ Real.log R at h
  simpa using h


theorem log_ratio_series_lower {R : ℝ} (hR : 1 < R) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n,
      ((R - 1)/(R + 1)) ^ (2*i+1) / (2*i+1)) ≤ Real.log R := by
  exact (log_enclosed_by_odd_series hR n).1

theorem affine_open_cell_gain_gt_of_series
    (r : ℝ → ℝ) (α β l u : ℝ) (i : Fin 200) (bound : ℝ)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u)
    (hRl : 0 < α + β*l) (hRu : 0 < α + β*u)
    (hAffine : ∀ t ∈ Ioo l u, r t = α + β*t)
    (hCell : ∀ t ∈ Ioo l u,
      r t / a ∈ Ioo (floorGrid i.val) (floorGrid (i.val+1)))
    (hRange : ∀ t ∈ Ioo l u, r t / a ∈ Icc (1:ℝ) 5)
    (hClamp : ∀ t ∈ Ioo l u, (2:ℝ) ≤ r t / a)
    (hDelta : 0 ≤ ((H430Numerators i - H248Numerators i : ℤ) : ℝ))
    (hRatio : 1 < (u * (α + β*l)) / (l * (α + β*u)))
    (n : ℕ)
    (hCert : bound <
      (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2^80 : ℝ)) *
        (4 / α) *
        (2 * ∑ j ∈ Finset.range n,
          (((u * (α + β*l)) / (l * (α + β*u)) - 1) /
            ((u * (α + β*l)) / (l * (α + β*u)) + 1)) ^ (2*j+1) /
          (2*j+1))) :
    bound < (∫ t in l..u, branchTableGain r t) := by
  rw [affine_open_cell_gain_integral r α β l u i hα hl hlu
    hRl hRu hAffine hCell hRange hClamp]
  have hpos : 0 ≤ (((H430Numerators i - H248Numerators i : ℤ) : ℝ) /
        (2^80 : ℝ)) * (4/α) := by
    apply mul_nonneg
    · exact div_nonneg hDelta (by positivity)
    · exact div_nonneg (by norm_num) hα.le
  exact lt_of_lt_of_le hCert
    (mul_le_mul_of_nonneg_left (log_ratio_series_lower hRatio n) hpos)


end ImbalancedChen.Part5UpperTables.OriginalU34
