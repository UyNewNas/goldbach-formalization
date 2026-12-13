import ImbalancedChen.SelectedPrefixBoxCap
import Mathlib.Tactic

/-! V4 F001–F030 local candidates, not compiled in this round.
F016: historical unified maximum, with explicit empty-complement convention.
F029.range / F030.range: algebraic stage only; geometric window suppliers
and original policy bindings must be supplied independently. -/

namespace ImbalancedChen.V4Early

open scoped BigOperators

/-- The full selection contributes no complementary gate constraints. -/
theorem fullSelection_lowerSet {n : ℕ} (old : ℚ) (u : Fin n → ℚ) :
    selectedCapLowerSet (Finset.univ : Finset (Fin n)) old u =
      insert old (insert (1 / 2) (Finset.univ.image (prefixSquareExpr u))) := by
  simp [selectedCapLowerSet]

/-- The zero-default complement maximum for nonnegative log coordinates. -/
def complementGateSet {n : ℕ} (I : Finset (Fin n)) (t : Fin n → ℚ) : Finset ℚ :=
  insert 0 ((Finset.univ \ I).image (selectedSquareExpr I t))

def complementGate {n : ℕ} (I : Finset (Fin n)) (t : Fin n → ℚ) : ℚ :=
  (complementGateSet I t).max' ⟨0, by simp [complementGateSet]⟩

/-- In the all-selected case the manuscript's separate G_I is exactly zero. -/
theorem complementGate_fullSelection {n : ℕ} (t : Fin n → ℚ) :
    complementGate (Finset.univ : Finset (Fin n)) t = 0 := by
  simp [complementGate, complementGateSet]

/-- The explicit zero-default gate is bounded by the historical unified cap.
The complete-prefix constraints are retained in that cap. -/
theorem complementGate_le_capLower {n : ℕ} (I : Finset (Fin n))
    (old : ℚ) (u : Fin n → ℚ) :
    complementGate I u ≤ selectedCapLower I old u := by
  unfold complementGate
  apply (Finset.max'_le_iff _ _).mpr
  intro a ha
  simp only [complementGateSet, Finset.mem_insert, Finset.mem_image] at ha
  rcases ha with rfl | ⟨j, hj, rfl⟩
  · exact (by norm_num : (0 : ℚ) ≤ 1 / 2).trans (selectedCapLower_half_le I old u)
  · exact selectedCapLower_selected_le I old u j (Finset.mem_sdiff.mp hj).2

/-- F029.range: retain the independent weak threefold window. The ancestor
cube supplies the left inequality, not the upper window. -/
theorem rankSix_range {r t5 L S6 U5 M : ℝ}
    (hr : 0 < r) (ht : r < t5) (hCube : 2 * t5 - r < L - S6)
    (hLU : L ≤ U5) (hUM : U5 < M) (hWindow : M - S6 ≤ 3 * r) :
    1 < (L - S6) / r ∧ (L - S6) / r ≤ (U5 - S6) / r ∧
      (U5 - S6) / r < (M - S6) / r ∧ (M - S6) / r ≤ 3 := by
  refine ⟨(lt_div_iff₀ hr).2 ?_, (div_le_div_iff_of_pos_right hr).2 ?_,
    (div_lt_div_iff_of_pos_right hr).2 ?_, (div_le_iff₀ hr).2 hWindow⟩
  · linarith
  · linarith
  · linarith

/-- F030.range: the original open-domain strict window remains a separate
hypothesis. This does not assert the window on arbitrary retained prefixes. -/
theorem rankEight_range {r t7 H7 S8 lam6 R6 M : ℝ}
    (hr : 0 < r) (ht : r < t7) (hH : H7 - S8 = 2 * t7 - r)
    (hCube : H7 < lam6) (hLR : lam6 ≤ R6) (hRM : R6 < M)
    (hWindow : M - S8 < 3 * r) :
    1 < (lam6 - S8) / r ∧ (lam6 - S8) / r ≤ (R6 - S8) / r ∧
      (R6 - S8) / r < (M - S8) / r ∧ (M - S8) / r < 3 := by
  refine ⟨(lt_div_iff₀ hr).2 ?_, (div_le_div_iff_of_pos_right hr).2 ?_,
    (div_lt_div_iff_of_pos_right hr).2 ?_, (div_lt_iff₀ hr).2 hWindow⟩
  · linarith
  · linarith
  · linarith

end ImbalancedChen.V4Early

