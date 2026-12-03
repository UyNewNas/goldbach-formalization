import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rational affine endpoint evaluation shared by the original
fourth-cap producer and the sixteen-policy box certificates. -/

namespace ImbalancedChen.P2OriginalFourthCapProducerInterface

open scoped BigOperators

abbrev Point := Fin 4 → ℝ
abbrev QEndpoint := Fin 4 → ℚ

structure Affine where
  constant : ℚ
  coefficient : Fin 4 → ℚ

def Affine.eval (a : Affine) (t : Point) : ℝ :=
  a.constant + ∑ i, (a.coefficient i : ℝ) * t i

def Affine.neg (a : Affine) : Affine := ⟨-a.constant, fun i => -a.coefficient i⟩
def Affine.sub (a b : Affine) : Affine :=
  ⟨a.constant - b.constant, fun i => a.coefficient i - b.coefficient i⟩

/-- The literal coefficient-sign endpoint evaluation in the producer. -/
def Affine.lower (a : Affine) (lo hi : QEndpoint) : ℚ :=
  a.constant + ∑ i, if 0 ≤ a.coefficient i then a.coefficient i * lo i
    else a.coefficient i * hi i

/-- Exactly the producer's upper(a)=-lower(-a). -/
def Affine.upper (a : Affine) (lo hi : QEndpoint) : ℚ := -a.neg.lower lo hi

theorem Affine.eval_neg (a : Affine) (t : Point) : a.neg.eval t = -a.eval t := by
  simp [Affine.eval, Affine.neg, Finset.sum_neg_distrib]; ring

theorem Affine.eval_sub (a b : Affine) (t : Point) :
    (a.sub b).eval t = a.eval t - b.eval t := by
  simp only [Affine.eval, Affine.sub, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem Affine.lower_le_eval (a : Affine) (lo hi : QEndpoint) (t : Point)
    (hl : ∀ i, (lo i : ℝ) ≤ t i) (hu : ∀ i, t i ≤ (hi i : ℝ)) :
    (a.lower lo hi : ℝ) ≤ a.eval t := by
  have hs (i : Fin 4) :
      ((if 0 ≤ a.coefficient i then a.coefficient i * lo i
        else a.coefficient i * hi i : ℚ) : ℝ) ≤ (a.coefficient i : ℝ) * t i := by
    by_cases hc : 0 ≤ a.coefficient i
    · simp only [if_pos hc, Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hl i) (by exact_mod_cast hc)
    · simp only [if_neg hc, Rat.cast_mul]
      exact mul_le_mul_of_nonpos_left (hu i) (by exact_mod_cast (le_of_not_ge hc))
  calc
    (a.lower lo hi : ℝ) = (a.constant : ℝ) + ∑ i,
      ((if 0 ≤ a.coefficient i then a.coefficient i * lo i
        else a.coefficient i * hi i : ℚ) : ℝ) := by simp only [Affine.lower, Rat.cast_add, Rat.cast_sum]
    _ ≤ (a.constant : ℝ) + ∑ i, (a.coefficient i : ℝ) * t i :=
      add_le_add_right (Finset.sum_le_sum (fun i _ => hs i)) _
    _ = a.eval t := rfl

theorem Affine.eval_le_upper (a : Affine) (lo hi : QEndpoint) (t : Point)
    (hl : ∀ i, (lo i : ℝ) ≤ t i) (hu : ∀ i, t i ≤ (hi i : ℝ)) :
    a.eval t ≤ (a.upper lo hi : ℝ) := by
  have hn := a.neg.lower_le_eval lo hi t hl hu
  rw [Affine.eval_neg] at hn
  simp only [Affine.upper, Rat.cast_neg]
  linarith

end ImbalancedChen.P2OriginalFourthCapProducerInterface
