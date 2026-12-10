import ImbalancedChen.P5U1011SingletonTrimPayment
import ImbalancedChen.PowerErrorBudget

namespace ImbalancedChen.P5Z.U1011SingletonTrimAsymptotic
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts U1011SingletonTrimPayment

/-- Uniform power saving for the existing rank-one trim residual. The
constant precedes N, Q and rho. The original modulus premises remain
visible until the native U10/U11 coefficient is instantiated. -/
theorem trim_residual_power (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
        Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
        |primeProductSignedError 1 N N Q rho
          (fun p => 1-primeTrim N κ (labelledProduct p : ℝ))| ≤
          C * (N : ℝ) ^ (1-κ/2) := by
  obtain ⟨Cτ,hCτ,htau⟩ := Part3.M001.divisor_pow_subpower 1 (half_pos hκ)
  refine ⟨3 * (Cτ + 4 * (1 + 1 / (κ/2))),by positivity,?_⟩
  filter_upwards [((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 : ℝ), eventually_ge_atTop (2 : ℕ)] with N hlarge hN
  intro Q rho hQ hρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  let T := (N : ℝ) ^ (1-κ)
  let Y := Nat.ceil (2*T)
  have hT : 1 ≤ T := Real.one_le_rpow hN1 (by linarith)
  have hYlo : 2*T ≤ (Y : ℝ) := Nat.le_ceil _
  have hYhi : (Y : ℝ) ≤ 3*T := by
    have hh := (Nat.ceil_lt_add_one (show 0 ≤ 2*T by positivity)).le
    dsimp [Y]
    linarith
  have hprod : T * (N : ℝ) ^ κ = N := by
    dsimp [T]
    rw [← Real.rpow_add hNpos,sub_add_cancel,Real.rpow_one]
  change (4 : ℝ) ≤ (N : ℝ) ^ κ at hlarge
  have hbig := mul_le_mul_of_nonneg_left hlarge (zero_le_one.trans hT)
  rw [hprod] at hbig
  have hYN : Y < N := by
    exact_mod_cast (show (Y : ℝ) < (N : ℝ) by linarith)
  have hpow : 1 ≤ (N : ℝ) ^ (κ/2) := Real.one_le_rpow hN1 (half_pos hκ).le
  have hτ : ∀ d : ℕ, 0 < d → d ≤ N →
      (d.divisors.card : ℝ) ≤ Cτ * (N : ℝ) ^ (κ/2) := by
    intro d hd hdN
    have hh := htau d hd
    rw [pow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hdN) (half_pos hκ).le) hCτ.le)
  have hfinite := trim_residual_finite N Y Q rho κ hYN hYlo hQ hρ
    (Cτ * (N : ℝ) ^ (κ/2)) (by positivity) hτ
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg N) (half_pos hκ)
  have hbudget : Cτ * (N : ℝ) ^ (κ/2) + 4 * (1 + Real.log (max 1 (N : ℝ))) ≤
      (Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (κ/2) := by
    rw [max_eq_right hN1]
    linarith only [hlog,hpow,
      show (Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (κ/2) =
        Cτ * (N : ℝ) ^ (κ/2) + 4 * ((N : ℝ) ^ (κ/2) + (N : ℝ) ^ (κ/2) / (κ/2)) by ring]
  calc
    _ ≤ _ := hfinite
    _ ≤ (Y : ℝ) * ((Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (κ/2)) :=
      mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
    _ ≤ (3*T) * ((Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (κ/2)) :=
      mul_le_mul_of_nonneg_right hYhi (by positivity)
    _ = 3 * (Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (1-κ/2) := by
      dsimp [T]
      rw [show (3 * (N : ℝ) ^ (1-κ)) *
        ((Cτ + 4 * (1 + 1 / (κ/2))) * (N : ℝ) ^ (κ/2)) =
        3 * (Cτ + 4 * (1 + 1 / (κ/2))) *
          ((N : ℝ) ^ (1-κ) * (N : ℝ) ^ (κ/2)) by ring,
        ← Real.rpow_add hNpos, show 1-κ+κ/2 = 1-κ/2 by ring]

/-- Arbitrarily small cost at the actual singular normalization, with
exactly the same rank-one trim and the same modulus premises. -/
theorem trim_residual_paid (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
      |primeProductSignedError 1 N N Q rho
        (fun p => 1-primeTrim N κ (labelledProduct p : ℝ))| ≤
        δ * singularNormalization N := by
  obtain ⟨C,_,hpower⟩ := trim_residual_power κ hκ hκ1
  filter_upwards [hpower, eventually_powerLog_le_singularNormalization C (1-κ/2) 0
    (by linarith) δ hδ] with N hN hpay
  intro Q rho hQ hrho
  exact (hN Q rho hQ hrho).trans (by simpa only [pow_zero,mul_one] using hpay)

end
end ImbalancedChen.P5Z.U1011SingletonTrimAsymptotic
