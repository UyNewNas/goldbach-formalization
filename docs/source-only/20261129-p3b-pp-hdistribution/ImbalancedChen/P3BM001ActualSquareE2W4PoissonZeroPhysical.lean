import ImbalancedChen.P3BM001ActualSquareE2W4PoissonZero
import ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps

/-! F041, the returned zero-frequency term on the actual occupied W4
blocks at the retained height. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private source_output_bounds from ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity

/-- The original physical carriers supply the divisor size bound for the
Poisson zero term. An actual nonzero beta coefficient certifies the
ordinate scale; a block of zero coefficients has zero contribution. -/
theorem f041ActualBeta_zeroPoisson_sq_le_physical {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {σ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (j k d R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
      (p : F041W4Block) (Y Z : ℝ) (negative : Bool),
      j ∈ dyadicIndexCarrier (actualProductCap a) →
      k ∈ dyadicIndexCarrier (actualProductCap a) → 0 < d →
      (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2 * R)).Nonempty →
      (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2 * S)).Nonempty →
      p ∈ f041W4OccupiedBlocks a d R S i → a.residue ≠ 0 → 0 ≤ Y → 1 ≤ Z →
      let H := actualSquareE2Cutoff a j k
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
      let β := f041ActualBeta a k S i y p₁ t H p
      ‖∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q‖ ^ 2 ≤
        K * a.scale ^ ε * ((2 : ℝ)^p.1)^2 * Y * Z * ∑ q ∈ T, ‖β q‖ ^ 2 := by
  obtain ⟨K, hK, hBound⟩ :=
    f041ActualBeta_zeroPoisson_sq_le_subpower (κ := κ + 101) (by linarith) hε
  refine ⟨K, hK, ?_⟩
  intro B σ c₀ a ha hσ j k d R S i y p₁ t p Y Z negative hj hk hd hR hS hp hResidue hY hZ H T β
  obtain ⟨hx1, hS0, hH0, hSc, hHc, hFc, _⟩ :=
    f041ActualSquareE2_physicalCaps ha hσ j k d R S i hj hk hd hR hS p hp
  let x := a.scale
  let F : ℝ := 2 ^ p.2.2
  have hx2 : 2 ≤ x := (f041Physical_atom_caps ha hσ).1
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS0
  have hF1 : 1 ≤ F := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  by_cases hNonzero : ∃ q ∈ T, β q ≠ 0
  · obtain ⟨q, hq, hb⟩ := hNonzero
    have hqInfo := (mem_filter.mp hq).2
    change f041ActualBeta a k S i y p₁ t H p q ≠ 0 at hb
    rw [f041ActualBeta_eq_active] at hb
    obtain ⟨v, hv, _⟩ := exists_ne_zero_of_sum_ne_zero hb
    have hv' := mem_filter.mp hv
    have hGate := (mem_filter.mp hv'.1).2.1
    have hAbs : (1 : ℤ) ≤ |f041W4H H v.1| := by
      have hn := abs_pos.mpr hGate.2.1
      omega
    have hH1 : 1 ≤ H := (show (1 : ℝ) ≤ |(f041W4H H v.1 : ℝ)| by exact_mod_cast hAbs).trans
      hGate.2.2
    have hSource := f041BetaPositiveTuple_mem a k S i y H p v hv'.1
      (by rw [hv'.2]; exact hqInfo.1)
    have hqCap := (source_output_bounds hS1 hH1 hF1 hSource).2.2.2
    rw [f041BetaPositiveTuple_output, hv'.2] at hqCap
    have hYcap : Y ≤ 8 * x ^ (96 : ℝ) := by
      calc
        _ ≤ (q.1.natAbs : ℝ) := hqInfo.2.2.1
        _ ≤ 8 * F * H * S := hqCap.le
        _ ≤ 8 * x ^ (32 : ℝ) * x ^ (32 : ℝ) * x ^ (32 : ℝ) := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hFc (by norm_num)) hHc hH0.le (by positivity))
            hSc (Nat.cast_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_assoc (8 : ℝ), ← Real.rpow_add hx, mul_assoc (8 : ℝ), ← Real.rpow_add hx]
          norm_num
    have h16 : (16 : ℝ) ≤ x ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast x 4]
      exact (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ)).le.trans
        (pow_le_pow_left₀ (by norm_num) hx2 4)
    have hY100 : 2 * Y ≤ x ^ (100 : ℝ) := by
      calc
        _ ≤ 16 * x ^ (96 : ℝ) := by linarith only [hYcap]
        _ ≤ x ^ (4 : ℝ) * x ^ (96 : ℝ) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
    have hSize : 2 * (a.residue.natAbs : ℝ) * Y ≤ x ^ (κ + 101) := by
      calc
        _ = (a.residue.natAbs : ℝ) * (2 * Y) := by ring
        _ ≤ x ^ (1 + κ) * x ^ (100 : ℝ) := by
          exact mul_le_mul ha.2.2.2.2.2.2.2.1 hY100 (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    exact hBound a k S i y p₁ t H p Y Z negative hResidue hx hY hZ hSize
  · have hZero : (∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q) = 0 := by
      apply sum_eq_zero
      intro q hq
      rw [show β q = 0 from not_ne_iff.mp (fun h => hNonzero ⟨q, hq, h⟩), zero_mul]
    rw [hZero]
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

end
end ImbalancedChen.Part3.M001
