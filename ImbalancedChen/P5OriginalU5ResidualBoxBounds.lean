import ImbalancedChen.CurrentChenP5OriginalU5EnhancedHarmonicTransport

/-! Corner enclosures for the original U5 residual on the closed boxes
used to certify the pair integral. -/

namespace ImbalancedChen.Part5OriginalUpsilon5CausalDictionary

open Set

/-- Each actual residual plane decreases in both coordinates, and the
same holds after the max/min operations of the original level. -/
theorem residual_antitoneOn_currentCube : AntitoneOn residual currentCube := by
  intro x hx y hy hxy
  rw [residual_eq_affine_circuit hx, residual_eq_affine_circuit hy]
  have hplane (j : Fin 4) : residualAffine j y ≤ residualAffine j x := by
    fin_cases j <;> simp [residualAffine, residualOffset, residualSlope] <;>
      linarith only [hxy 0, hxy 1]
  exact max_le_max (hplane 0) (max_le_max (min_le_min (hplane 1) (hplane 2)) (hplane 3))

/-- The upper and lower corners give the residual enclosure for the
whole box, including the endpoints needed in the adopted table lookup. -/
theorem residual_mem_Icc_of_coordinate_box {lo hi x : Fin 2 → ℝ}
    (hlo : lo ∈ currentCube) (hhi : hi ∈ currentCube) (hlx : lo ≤ x) (hxh : x ≤ hi) :
    residual x ∈ Icc (residual hi) (residual lo) := by
  have hx : x ∈ currentCube := fun i hi' =>
    ⟨(hlo i hi').1.trans (hlx i), (hxh i).trans (hhi i hi').2⟩
  exact ⟨residual_antitoneOn_currentCube hx hhi hxh, residual_antitoneOn_currentCube hlo hx hlx⟩

theorem argument_mem_Icc_of_coordinate_box {lo hi x : Fin 2 → ℝ}
    (hlo : lo ∈ currentCube) (hhi : hi ∈ currentCube) (hlx : lo ≤ x) (hxh : x ≤ hi) :
    argument x ∈ Icc (argument hi) (argument lo) := by
  have hr := residual_mem_Icc_of_coordinate_box hlo hhi hlx hxh
  have ha : 0 ≤ a := by norm_num [a]
  exact ⟨div_le_div_of_nonneg_right hr.1 ha, div_le_div_of_nonneg_right hr.2 ha⟩

end ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
