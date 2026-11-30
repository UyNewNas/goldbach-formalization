import ImbalancedChen.P5OriginalU5ProjectionReserve
import ImbalancedChen.CurrentChenPairHarmonicMean
import ImbalancedChen.ActualUpperDensityAssembly
import ImbalancedChen.RealHalfProductMassSuppliers

/-! The cumulative projection reserve on the original U5 triangle is
controlled by the actual pair harmonic mass and the prime prefix. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter Topology
open scoped BigOperators

/-- A fixed multiple of the manuscript scale bounds the reserve uniformly
over all nonnegative per-label tolerances. -/
theorem eventual_projection_reserve :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 ≤ η →
      projectionReserve N η ≤ (A * η) * singularNormalization N := by
  obtain ⟨A, hA, htri⟩ : ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ pairSupport N, 1 / (Nat.totient (t.1 * t.2) : ℝ)) ≤ A := by
    obtain ⟨L, hlim⟩ : ∃ L : ℝ, Tendsto (fun N : ℕ =>
        ∑ t ∈ pairSupport N, 1 / (Nat.totient (t.1 * t.2) : ℝ)) atTop (𝓝 L) :=
      ⟨_, tendsto_currentChenUpsilon5_harmonic_test (fun _ => (1 : ℝ)) continuousOn_const⟩
    have hA : L < |L| + 1 := by linarith only [le_abs_self L]
    exact ⟨|L| + 1, by positivity, ((tendsto_order.1 hlim).2 _ hA).mono (fun _ h => h.le)⟩
  obtain ⟨X, _, hX⟩ := exists_primeCounting_real_relative_error_threshold_of_real_pnt
    realHalfProduct_primeCounting_asymptotic_real 1 zero_lt_one
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [htri, eventually_ge_atTop (Nat.ceil X), eventually_ge_atTop (2 : ℕ)]
    with N hbound hNX hN
  intro η hη
  obtain ⟨_, hπ⟩ := hX (N : ℝ) ((Nat.le_ceil X).trans (by exact_mod_cast hNX))
  have hpref : chenPrimePrefix N = Nat.primesLE N := by
    ext q
    rw [mem_chenPrimePrefix, Nat.mem_primesLE]
  have hcard : ((chenPrimePrefix N).card : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    rw [hpref, Nat.primesLE_card_eq_primeCounting]
    simp only [Nat.floor_natCast, one_mul] at hπ
    linarith only [(abs_le.mp hπ).2]
  have hsum0 : 0 ≤ ∑ t ∈ pairSupport N, 1 / (Nat.totient (t.1 * t.2) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hm := mul_le_mul hcard hbound hsum0 (by positivity)
  calc
    projectionReserve N η =
        (((chenPrimePrefix N).card : ℝ) * (∑ t ∈ pairSupport N, 1 / (Nat.totient (t.1 * t.2) : ℝ))) *
          (η * (singularSeries N / Real.log (N : ℝ))) := by
      rw [projectionReserve, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ (2 * ((N : ℝ) / Real.log (N : ℝ)) * A) * (η * (singularSeries N / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hη (densityScale_pos hN).le)
    _ = _ := by rw [← sourceMassScale_mul_densityScale N]; ring

end

end ImbalancedChen.P5OriginalU5CausalFinite
