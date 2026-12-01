import ImbalancedChen.P3BLowerProductStrip
import ImbalancedChen.RealHalfProductMassSplit
import Mathlib.Tactic

/-!
# The lower physical product strip is unconditionally negligible

This is the index-2 physical margin in the original four-wall smooth
outer approximation. No Fourier, spectral, PNT or weight-distribution
premise is needed beyond the already-proved power-cutoff absorption.

Its elements all have complete product <= manuscript cutoff
2*N^(1-kappa), and each complete product has at most two ordered
labelled prime-factor representations. The bound includes squares.
-/

namespace ImbalancedChen.P3BLowerProductStrip

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.P4B

theorem eventually_lower_product_strip_card_le_massScale
    {b kappa width : ℝ} (hkappa : 0 < kappa) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop, Even N →
        ((physicalPairArithmeticStrip b N
          (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
          epsilon * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro epsilon hepsilon
  have heps4 : 0 < epsilon / 4 := by linarith
  have hcut :
      ∀ᶠ N : ℕ in atTop,
        manuscriptHalfProductCutoff kappa N + 1 ≤
          (epsilon / 4) * ((N : ℝ) / Real.log (N : ℝ)) :=
    eventually_manuscriptHalfProductCutoff_add_one_le_massScale
      hkappa (epsilon / 4) heps4
  filter_upwards [hcut, eventually_ge_atTop (2 : ℕ)] with
    N hsmall hN
  intro _hEven
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hT : 0 < manuscriptHalfProductCutoff kappa N := by
    unfold manuscriptHalfProductCutoff
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hNpos _)
  have hNat := lower_product_strip_card_le_two_ceil
    (b := b) (T := manuscriptHalfProductCutoff kappa N)
    (width := width) hN1 hT
  have hcount :
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
          2 * ((Nat.ceil (manuscriptHalfProductCutoff kappa N) : ℝ) + 1) := by
    exact_mod_cast hNat
  have hceil :
      (Nat.ceil (manuscriptHalfProductCutoff kappa N) : ℝ) <
        manuscriptHalfProductCutoff kappa N + 1 :=
    Nat.ceil_lt_add_one hT.le
  calc
    ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
          2 * ((Nat.ceil (manuscriptHalfProductCutoff kappa N) : ℝ) + 1) := hcount
    _ ≤ 4 * (manuscriptHalfProductCutoff kappa N + 1) := by
      linarith only [hceil, hT]
    _ ≤ 4 * ((epsilon / 4) *
        ((N : ℝ) / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ = epsilon * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BLowerProductStrip

#print axioms ImbalancedChen.P3BLowerProductStrip.eventually_lower_product_strip_card_le_massScale

