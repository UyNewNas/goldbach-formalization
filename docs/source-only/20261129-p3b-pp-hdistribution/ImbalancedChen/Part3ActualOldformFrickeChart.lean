import ImbalancedChen.Part3FrickeNormalizer

/-! Direct action of the literal normalized Fricke matrix. -/
namespace ImbalancedChen.Part3.LevelOldformFricke20261026a

open FrickeNormalizer
open scoped UpperHalfPlane MatrixGroups

/-- Direct action of the original normalized Fricke matrix. -/
theorem fricke_action_coe (N : ℕ) (hN : 0 < N) (z : UpperHalfPlane) :
    ((frickeSL N hN • z : UpperHalfPlane) : ℂ) = -1 / ((N : ℂ) * (z : ℂ)) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNr).ne'
  have hr2 : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt hNr.le
  calc
    _ = -1 / ((Real.sqrt (N : ℝ) : ℂ) ^ 2 * (z : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [frickeSL, frickeMatrix]
      field_simp [hr, z.ne_zero]
    _ = _ := by rw [hr2]

end ImbalancedChen.Part3.LevelOldformFricke20261026a
