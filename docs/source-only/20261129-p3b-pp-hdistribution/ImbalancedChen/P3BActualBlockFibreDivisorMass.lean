import ImbalancedChen.P3BActualSmoothFourierInsertion
import ImbalancedChen.P3BActualHBFactorTupleCard
import ImbalancedChen.P3BActualHBBlockNorm

/-! Absolute mass of the literal two-group arithmetic fibre. -/

namespace ImbalancedChen.P3BActualBlockFibreDivisorMass

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.zeta
open Part3
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualSmoothRoughCutoff P3BActualSmoothFourierInsertion
open P3BActualHBFactorTupleCard P3BActualHBBlockNorm
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem orderScalar_norm_le (o : Fin 3) : ‖orderScalar o‖ ≤ (3 : ℝ) := by
  fin_cases o <;> norm_num [orderScalar, Nat.choose, Complex.norm_real, Real.norm_eq_abs]

/-- Both original groups retain their ordered factor multiplicities.
The joint fibre is bounded by the divisor function of their total order. -/
theorem blockPairAbsoluteMass_le_fouvryTau
    (K N m : ℕ) (hm : m ≠ 0) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) :
    blockPairAbsoluteMass K N j order pair m ≤
      9 * (1 + Real.log (N : ℝ))^2 *
        (fouvryTau (2 * ((order 0).val + 1) + 2 * ((order 1).val + 1)) m : ℝ) := by
  classical
  let S := (Finset.univ : Finset (Fin 2 → Fin (N + 1))).filter (fun t => labelledProduct t = m)
  let g (t : Fin 2 → Fin (N + 1)) : ℕ × ℕ := ((t 0).val, (t 1).val)
  let L := 1 + Real.log (N : ℝ)
  let r (i : Fin 2) := 2 * ((order i).val + 1)
  let C := 9 * L^2
  let F (d : ℕ × ℕ) : ℝ := (fouvryTau (r 0) d.1 : ℝ) * (fouvryTau (r 1) d.2 : ℝ)
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hg : Function.Injective g := by
    intro t u h
    funext i
    apply Fin.ext
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hImage : S.image g ⊆ m.divisorsAntidiagonal := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨by simpa only [g, labelledProduct, Fin.prod_univ_two] using (Finset.mem_filter.mp ht).2, hm⟩
  have hPoint (t : Fin 2 → Fin (N + 1)) (ht : t ∈ S) :
      ‖blockPairArithmeticWeight K N j order pair t‖ ≤ C * F (g t) := by
    have hprod : (t 0).val * (t 1).val = m := by
      simpa only [labelledProduct, Fin.prod_univ_two] using (Finset.mem_filter.mp ht).2
    have hPos (i : Fin 2) : 0 < (t i).val := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply hm
      fin_cases i
      · change (t 0).val = 0 at hz
        rw [← hprod, hz, zero_mul]
      · change (t 1).val = 0 at hz
        rw [← hprod, hz, mul_zero]
    have hLog (i : Fin 2) : 1 + Real.log ((t i).val : ℝ) ≤ L := by
      apply add_le_add_right
      exact Real.log_le_log (by exact_mod_cast hPos i)
        (by exact_mod_cast Nat.le_of_lt_succ (t i).isLt)
    let z := chartRoughness K j
    let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1 / 3 : ℝ)
    have hSlot (i : Fin 2) (row : List Block) :
        ‖orderScalar (order i) * blockCoefficient z (y i) (order i).val (t i).val row‖ ≤
          (3 * L) * (fouvryTau (r i) (t i).val : ℝ) := by
      have h := norm_blockCoefficient_le_log_mul_card z (y i) (order i).val (t i).val row
      rw [card_factorTuples_eq_fouvryTau] at h
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (orderScalar_norm_le _)
        (h.trans (mul_le_mul_of_nonneg_right (hLog i) (Nat.cast_nonneg _))) (norm_nonneg _) (by norm_num)
    change ‖(orderScalar (order 0) * blockCoefficient z (y 0) (order 0).val (t 0).val pair.1) *
        (orderScalar (order 1) * blockCoefficient z (y 1) (order 1).val (t 1).val pair.2)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ ((3 * L) * (fouvryTau (r 0) (t 0).val : ℝ)) *
          ((3 * L) * (fouvryTau (r 1) (t 1).val : ℝ)) :=
        mul_le_mul (hSlot 0 pair.1) (hSlot 1 pair.2) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [C, F, g]; ring
  have hConv : (∑ d ∈ m.divisorsAntidiagonal, F d) = (fouvryTau (r 0 + r 1) m : ℝ) := by
    dsimp only [F]
    have hNat : (∑ d ∈ m.divisorsAntidiagonal, fouvryTau (r 0) d.1 * fouvryTau (r 1) d.2) =
        fouvryTau (r 0 + r 1) m := by
      rw [← ArithmeticFunction.mul_apply]
      simp only [fouvryTau, pow_add]
    exact_mod_cast hNat
  unfold blockPairAbsoluteMass
  rw [← Finset.sum_filter]
  change (∑ t ∈ S, ‖blockPairArithmeticWeight K N j order pair t‖) ≤ _
  calc
    _ ≤ ∑ t ∈ S, C * F (g t) := Finset.sum_le_sum hPoint
    _ = C * ∑ d ∈ S.image g, F d := by rw [Finset.mul_sum, Finset.sum_image hg.injOn]
    _ ≤ C * ∑ d ∈ m.divisorsAntidiagonal, F d :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hImage (fun d _ _ => by dsimp only [F]; positivity)) hC
    _ = _ := by rw [hConv]

end
end ImbalancedChen.P3BActualBlockFibreDivisorMass
