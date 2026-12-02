import ImbalancedChen.Part3ImaginaryRadialCutoffEnergy
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Native imaginary-order initial value uniqueness on the full cusp tail. -/

noncomputable section
open Set
open scoped NNReal

namespace ImbalancedChen.Part3.ImaginaryRadialInitialValueUniqueness20261026b

open ImaginaryRadialCutoffEnergy20261026b

/-- Equal values and equal derivatives fix the native tail solution. -/
theorem tail_initial_value_unique {tau R a : ℝ} {u v : ℝ → ℂ}
    (hu : TailSolution tau R u) (hv : TailSolution tau R v)
    (ha : R < a) (hvalue : u a = v a) (hderiv : deriv u a = deriv v a) :
    EqOn u v (Ioi R) := by
  intro r hr
  change R < r at hr
  let A := (R + min a r) / 2
  let B := max a r + 1
  let K : ℝ≥0 := ⟨Real.exp (2 * B) + tau^2 + 1, by positivity⟩
  let field : ℝ → ℂ × ℂ → ℂ × ℂ :=
    fun t z => (z.2, ((Real.exp (2*t) - tau^2 : ℝ) : ℂ) * z.1)
  have hA : R < A := by
    dsimp [A]
    linarith [lt_min ha hr]
  have haAB : a ∈ Ioo A B := by
    constructor
    · dsimp [A]
      linarith [min_le_left a r]
    · dsimp [B]
      linarith [le_max_left a r]
  have hrAB : r ∈ Ioo A B := by
    constructor
    · dsimp [A]
      linarith [min_le_right a r]
    · dsimp [B]
      linarith [le_max_right a r]
  have hfield (t : ℝ) (ht : t ∈ Ioo A B) : LipschitzWith K (field t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change max ‖x.2 - y.2‖
      ‖((Real.exp (2*t) - tau^2 : ℝ) : ℂ) * x.1 -
        ((Real.exp (2*t) - tau^2 : ℝ) : ℂ) * y.1‖ ≤
      (K : ℝ) * max ‖x.1-y.1‖ ‖x.2-y.2‖
    have hK : 1 ≤ (K : ℝ) := by
      change 1 ≤ Real.exp (2 * B) + tau^2 + 1
      linarith [Real.exp_pos (2 * B), sq_nonneg tau]
    have hc : ‖((Real.exp (2*t) - tau^2 : ℝ) : ℂ)‖ ≤ (K : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      change |Real.exp (2*t) - tau^2| ≤ Real.exp (2 * B) + tau^2 + 1
      have htB := (Real.exp_le_exp.mpr (by linarith [ht.2]) :
        Real.exp (2*t) ≤ Real.exp (2*B))
      exact abs_le.mpr ⟨by linarith [Real.exp_pos (2*t), Real.exp_pos (2*B)],
        by linarith [sq_nonneg tau]⟩
    apply max_le
    · calc
        _ ≤ max ‖x.1-y.1‖ ‖x.2-y.2‖ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul hc (le_max_left _ _) (norm_nonneg _) K.prop
  let jet (w : ℝ → ℂ) (t : ℝ) : ℂ × ℂ := (w t, deriv w t)
  have hjet {w : ℝ → ℂ} (hw : TailSolution tau R w) (t : ℝ) (ht : t ∈ Ioo A B) :
      HasDerivAt (jet w) (field t (jet w t)) t ∧ jet w t ∈ (univ : Set (ℂ × ℂ)) := by
    have htR := hA.trans ht.1
    exact ⟨(hw t htR).1.prodMk (hw t htR).2, mem_univ _⟩
  have heq : jet u a = jet v a := Prod.ext hvalue hderiv
  exact congrArg Prod.fst
    (ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t ht => (hfield t ht).lipschitzOnWith) haAB (hjet hu) (hjet hv) heq hrAB)

end ImbalancedChen.Part3.ImaginaryRadialInitialValueUniqueness20261026b
