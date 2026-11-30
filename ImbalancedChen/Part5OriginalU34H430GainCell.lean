import ImbalancedChen.Part5OriginalU34H430OpenCell

/-! General open-cell reconstruction of the genuine original H248→H430
physical upper-table saving. This supplies a reusable interface for each
of the 219 strict positive subintervals, with the real H248/H430 data. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid floorValue)

theorem branchTableGain_eq_literal_open_cell
    (r : ℝ → ℝ) (t : ℝ) (i : Fin 200)
    (hs : r t / a ∈ Icc (1 : ℝ) 5)
    (hc : r t / a ∈ Ioo (floorGrid i.val) (floorGrid (i.val + 1)))
    (h2 : (2 : ℝ) ≤ r t / a) :
    branchTableGain r t =
      (((H430Numerators i - H248Numerators i : ℤ) : ℝ) / (2 ^ 80 : ℝ)) *
        branchWeight r t := by
  have hnew : upperRoot H430Numerators (r t / a) =
      floorValue H430Numerators i := by
    unfold upperRoot
    rw [max_eq_right h2]
    exact upperFloor_eq_floorValue_on_open_cell H430Numerators i hs hc
  have hold : upperRoot H248Numerators (r t / a) =
      floorValue H248Numerators i := by
    unfold upperRoot
    rw [max_eq_right h2]
    exact upperFloor_eq_floorValue_on_open_cell H248Numerators i hs hc
  unfold branchTableGain
  rw [hnew, hold]
  simp only [floorValue, ← sub_div, Int.cast_sub]

end ImbalancedChen.Part5UpperTables.OriginalU34

