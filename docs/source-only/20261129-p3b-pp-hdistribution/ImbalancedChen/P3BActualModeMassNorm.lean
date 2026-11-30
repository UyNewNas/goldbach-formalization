import ImbalancedChen.P3BActualBlockFibreDivisorMass

/-! Pointwise bounds for the actual separated Fourier mode mass. -/

namespace ImbalancedChen.P3BActualModeMassNorm

open scoped BigOperators
open Part3
open P5Z.LiteralHeathBrownOccurrenceWords
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualSmoothFourierInsertion P3BActualBlockFibreDivisorMass
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem blockCoefficient_at_zero (z y : ℝ) (order : ℕ) (row : List Block) :
    blockCoefficient z y order 0 row = 0 := by
  unfold blockCoefficient
  apply Finset.sum_eq_zero
  intro ps hps
  obtain ⟨_, hprod, hpos⟩ := factorTuples_spec _ _ _ hps
  exact False.elim ((List.prod_pos hpos).ne' hprod)

theorem modeBlockMass_zero
    (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (xi : EuclideanSpace ℝ (Fin 2)) :
    modeBlockMass K N j order pair xi 0 = 0 := by
  classical
  unfold modeBlockMass finiteProductMass
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : labelledProduct t = 0
  · rw [if_pos ht]
    have hProd : (t 0).val * (t 1).val = 0 := by
      simpa only [labelledProduct, Fin.prod_univ_two] using ht
    rcases mul_eq_zero.mp hProd with h | h <;>
      simp only [blockPairArithmeticWeight, h, blockCoefficient_at_zero, mul_zero, zero_mul]
  · rw [if_neg ht]

theorem norm_modeBlockMass_le_fouvryTau
    (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (xi : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    ‖modeBlockMass K N j order pair xi m‖ ≤
      9 * (1 + Real.log (N : ℝ))^2 *
        (fouvryTau (2 * ((order 0).val + 1) + 2 * ((order 1).val + 1)) m : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [modeBlockMass_zero]
  · exact (norm_modeBlockMass_le_absoluteMass K N j order pair xi m).trans
      (blockPairAbsoluteMass_le_fouvryTau K N m hm j order pair)

end ImbalancedChen.P3BActualModeMassNorm
