import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! The U3 tail positive-measure clamp retains the literal two-neighbor
minimum at the original knot s=2; not an open-cell simplification. -/
namespace ImbalancedChen.Part5UpperTables
open Set
open Part5OriginalUpsilon5CausalDictionary
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem upperFloor_two_eq_knot50 (nums : Fin 200 → ℤ) :
    upperFloor nums 2 = floorKnotValue nums (50 : Fin 201) := by
  classical
  unfold upperFloor
  rw [Finset.sum_eq_single (Sum.inr (50 : Fin 201))]
  · have hm : (2 : ℝ) ∈ upperAtomSet (Sum.inr (50 : Fin 201)) := by
      norm_num [upperAtomSet, floorGrid]
    simp only [indicator_of_mem hm, floorAtomValue]
  · intro b _ hb
    have hn : (2 : ℝ) ∉ upperAtomSet b := by
      cases b with
      | inl i =>
        intro h
        have hl : floorGrid i.val < (2:ℝ) := h.2.1
        have hu : (2:ℝ) < floorGrid (i.val+1) := h.2.2
        have h0 : (i.val:ℝ) < 50 := by
          dsimp [floorGrid] at hl
          linarith only [hl]
        have h1 : (49:ℝ) < i.val := by
          dsimp [floorGrid] at hu
          push_cast at hu
          linarith only [hu]
        have h0' : i.val < 50 := by exact_mod_cast h0
        have h1' : 49 < i.val := by exact_mod_cast h1
        omega
      | inr j =>
        intro h
        have hj : j.val = 50 := by
          have he : (2:ℝ) = floorGrid j.val := by simpa using h.2
          dsimp [floorGrid] at he
          have hr : (j.val:ℝ) = 50 := by linarith only [he]
          exact_mod_cast hr
        apply hb
        exact congrArg Sum.inr (Fin.ext hj)
    exact indicator_of_notMem hn _
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem upperRoot_eq_knot50_of_le_two (nums : Fin 200 → ℤ) {s : ℝ}
    (hs : s ≤ 2) :
    upperRoot nums s = floorKnotValue nums (50 : Fin 201) := by
  unfold upperRoot
  rw [max_eq_left hs]
  exact upperFloor_two_eq_knot50 nums

end ImbalancedChen.Part5UpperTables

