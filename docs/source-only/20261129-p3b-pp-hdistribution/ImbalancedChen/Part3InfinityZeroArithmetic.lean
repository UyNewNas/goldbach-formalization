import ImbalancedChen.Part3Gamma0ParabolicBottomRow
import Mathlib.Tactic

/-! The integral zero-cusp double-orbit classification used by the cusp-one conversion. -/

namespace ImbalancedChen.Part3.InfinityZeroArithmetic20261025a
noncomputable section
open Matrix Matrix.SpecialLinearGroup MatrixGroups
open scoped MatrixGroups ModularGroup
open Gamma0ParabolicBottomRow20261025a

/-- The actual integral right parabolic at the normalized zero cusp. -/
def zeroParabolic (N : ℕ) (v : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; -(N : ℤ) * v, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The actual zero-cusp two-sided parabolic action. -/
def zeroTranslateBoth (N : ℕ) (u v : ℤ) (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ModularGroup.T ^ u * g * zeroParabolic N v

private theorem zeroParabolic_right_lower (N : ℕ) (v : ℤ) (g : SL(2, ℤ)) :
    (g * zeroParabolic N v) 1 0 = g 1 0 - (N : ℤ) * v * g 1 1 ∧
    (g * zeroParabolic N v) 1 1 = g 1 1 := by
  constructor
  · change ((g.1 * (zeroParabolic N v).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = _
    rw [(Matrix.two_mul_expl g.1 (zeroParabolic N v).1).2.2.1]
    change g 1 0 * 1 + g 1 1 * (-(N : ℤ) * v) = _
    ring
  · change ((g.1 * (zeroParabolic N v).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = _
    rw [(Matrix.two_mul_expl g.1 (zeroParabolic N v).1).2.2.2]
    change g 1 0 * 0 + g 1 1 * 1 = _
    simp

theorem zeroTranslateBoth_lower (N : ℕ) (u v : ℤ) (g : SL(2, ℤ)) :
    zeroTranslateBoth N u v g 1 0 = g 1 0 - (N : ℤ) * v * g 1 1 ∧
    zeroTranslateBoth N u v g 1 1 = g 1 1 := by
  unfold zeroTranslateBoth
  rw [mul_assoc]
  have hrow := bottomRow_left_translation u (g * zeroParabolic N v)
  have ⟨h₀, h₁⟩ := zeroParabolic_right_lower N v g
  exact ⟨(congrFun hrow 0).trans h₀, (congrFun hrow 1).trans h₁⟩

/-- The actual infinity-to-zero double cosets at nonzero denominator d
are exactly d together with k modulo d. Sufficiency uses the genuine
actual equal-bottom-row theorem after the derived right parabolic action. -/
theorem zero_double_coset_iff (N : ℕ) (hN : 0 < N) (g h : SL(2, ℤ))
    (k l : ℤ) (hg : g 1 0 = (N : ℤ) * k) (hh : h 1 0 = (N : ℤ) * l) :
    (∃ u v : ℤ, h = zeroTranslateBoth N u v g) ↔
      h 1 1 = g 1 1 ∧ g 1 1 ∣ l - k := by
  constructor
  · rintro ⟨u, v, rfl⟩
    have hlow := zeroTranslateBoth_lower N u v g
    refine ⟨hlow.2, ?_⟩
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    have hmul : (N : ℤ) * (l - (k - v * g 1 1)) = 0 := by
      rw [hg] at hlow
      nlinarith [hlow.1, hh]
    have hl : l = k - v * g 1 1 := by
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hN0)
    refine ⟨-v, ?_⟩
    nlinarith [hl]
  · rintro ⟨hd, ⟨w, hw⟩⟩
    let v : ℤ := -w
    have ⟨h₀, h₁⟩ := zeroParabolic_right_lower N v g
    have hrows : bottomRow h = bottomRow (g * zeroParabolic N v) := by
      funext j
      fin_cases j
      · change h 1 0 = (g * zeroParabolic N v) 1 0
        rw [h₀, hg, hh]
        dsimp only [v]
        linear_combination (N : ℤ) * hw
      · exact hd.trans h₁.symm
    obtain ⟨u, hu⟩ := (bottomRow_eq_iff_left_translation (g * zeroParabolic N v) h).mp hrows
    exact ⟨u, v, by simpa only [zeroTranslateBoth, mul_assoc] using hu⟩

end
end ImbalancedChen.Part3.InfinityZeroArithmetic20261025a
