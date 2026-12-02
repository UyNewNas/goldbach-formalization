import ImbalancedChen.P3BActualTwoLongMass
import ImbalancedChen.Part3BrunScalarBounds
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.P3BActualTwoLongMass
noncomputable section
open Classical Finset Filter Part3 Part3.BrunScalarBounds
open scoped BigOperators Topology
open P3BActualTwoLongFibres P3BActualSmoothBlockOrders
open P3BActualSmoothRoughCutoff P3BActualSmoothFourierInsertion
open P3BActualSmoothNoMediumGeometry P3BActualSmoothNoMediumReserves
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition
open private rawProduct_le_pow from ImbalancedChen.P5ActualHBMediumBranchPartition
open private weighted_nonzero_parts chartWeight_ne_zero_geometry from ImbalancedChen.P3BActualSmoothCarrierWidening
open private chartScale_lt_twice_coordinate from ImbalancedChen.P3BActualSmoothNoMediumReserves

/-- The short-mass budget for the actual selected indices is obtained
from their surviving short blocks, not a pointwise divisor estimate.
The fixed margin 30*zeta < 1/20 pays all logarithms uniformly. -/
theorem eventually_occupied_shortPair_mass_le_power
    (K : ℕ) {b kappa width zeta : ℝ} (hwidth : 0 < width)
    (hzeta : 0 < zeta) (hgap : 30*zeta < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (_h₀ : pair.1.length = 2*((order 0).val+1))
        (_h₁ : pair.2.length = 2*((order 1).val+1))
        (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
        let A := originalLower (completeChartScale j) zeta
        (∀ k (hk : k < pair.1.length), k ≠ i₀.val → (lower (pair.1[k]'hk) : ℝ) < A) →
        (∀ k (hk : k < pair.2.length), k ≠ i₁.val → (lower (pair.2[k]'hk) : ℝ) < A) →
        ∀ eta₀ eta₁ : ℝ,
          let z := chartRoughness K j
          let y (i : Fin 2) := (2*(2:ℝ)^j i)^(1/3:ℝ)
          (∑ m ∈ Icc 1 (N*N), ‖shortPairCoefficient N
            (selectedShortCoefficient z (y 0) eta₀ (order 0) pair.1 i₀)
            (selectedShortCoefficient z (y 1) eta₁ (order 1) pair.2 i₁) m‖) ≤
            (N:ℝ)^(1/20:ℝ) := by
  let D := 4 * Real.exp width
  let C := 9 * (2:ℝ)^10 * D^(30*zeta)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpow := BrunScalarBounds.eventually_const_mul_log_rpow_le_rpow C 10
    (1/20 - 30*zeta) (sub_pos.mpr hgap)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hpow, ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℕ)] with N hPay hLog hN
  intro j order pair t hOcc h₀ h₁ i₀ i₁ A hs₀ hs₁ eta₀ eta₁ z y
  have hJ := selected_shortPair_mass_le N z (y 0) (y 1) eta₀ eta₁
    (order 0) (order 1) pair.1 pair.2 h₀ h₁ i₀ i₁
  let X := completeChartScale j
  have hx1 : 1 ≤ X := by
    unfold X completeChartScale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hA1 : 1 ≤ A := Real.one_le_rpow hx1 (by positivity)
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hS₀ : rawProduct (pair.1.eraseIdx i₀.val) ≤ A^(pair.1.length-1) := by
    rw [← List.length_eraseIdx_of_lt i₀.isLt]
    apply rawProduct_le_pow hA0
    intro u hu
    obtain ⟨k,hk,hne,he⟩ := List.mem_eraseIdx_iff_getElem.mp hu
    rw [← he]
    exact (hs₀ k hk hne).le
  have hS₁ : rawProduct (pair.2.eraseIdx i₁.val) ≤ A^(pair.2.length-1) := by
    rw [← List.length_eraseIdx_of_lt i₁.isLt]
    apply rawProduct_le_pow hA0
    intro u hu
    obtain ⟨k,hk,hne,he⟩ := List.mem_eraseIdx_iff_getElem.mp hu
    rw [← he]
    exact (hs₁ k hk hne).le
  have hlen : (pair.1.length-1)+(pair.2.length-1) ≤ 10 := by
    have ho₀ := (order 0).isLt
    have ho₁ := (order 1).isLt
    omega
  have hprod : rawProduct (pair.1.eraseIdx i₀.val) *
      rawProduct (pair.2.eraseIdx i₁.val) ≤ A^10 := by
    calc
      _ ≤ A^(pair.1.length-1)*A^(pair.2.length-1) :=
        mul_le_mul hS₀ hS₁ (rawProduct_nonneg _) (by positivity)
      _ = A^((pair.1.length-1)+(pair.2.length-1)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hA1 hlen
  have hChart := (weighted_nonzero_parts hOcc).1
  obtain ⟨hPos, _, hCap⟩ := chartWeight_ne_zero_geometry hN hwidth hChart
  have hX : X ≤ D*(N:ℝ) := by
    have h0 := (chartScale_lt_twice_coordinate hChart 0).le
    have h1 := (chartScale_lt_twice_coordinate hChart 1).le
    change (2:ℝ)^j 0 * (2:ℝ)^j 1 ≤ _
    change ((t 0).val:ℝ)*((t 1).val:ℝ) < Real.exp width*(N:ℝ) at hCap
    calc
      _ ≤ (2*((t 0).val:ℝ))*(2*((t 1).val:ℝ)) :=
        mul_le_mul h0 h1 (by positivity) (by positivity)
      _ = 4*(((t 0).val:ℝ)*((t 1).val:ℝ)) := by ring
      _ ≤ D*(N:ℝ) := by dsimp [D]; linarith only [hCap]
  have hx : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hAPow : A^10 ≤ D^(30*zeta)*(N:ℝ)^(30*zeta) := by
    change (X^(3*zeta))^10 ≤ _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx1)]
    norm_num only [Nat.cast_ofNat]
    rw [show 3*zeta*10 = 30*zeta by ring]
    exact (Real.rpow_le_rpow (zero_le_one.trans hx1) hX (by positivity)).trans_eq
      (Real.mul_rpow hD.le hx.le)
  have hL : 1+Real.log (N:ℝ) ≤ 2*Real.log (N:ℝ) := by linarith only [hLog]
  have hL0 : 0 ≤ 1+Real.log (N:ℝ) := by positivity
  refine hJ.trans ?_
  change 9*(1+Real.log (N:ℝ))^10*rawProduct (pair.1.eraseIdx i₀.val)*
    rawProduct (pair.2.eraseIdx i₁.val) ≤ _
  calc
    _ = 9*(1+Real.log (N:ℝ))^10*(rawProduct (pair.1.eraseIdx i₀.val)*
      rawProduct (pair.2.eraseIdx i₁.val)) := by ring
    _ ≤ 9*(2*Real.log (N:ℝ))^10*(D^(30*zeta)*(N:ℝ)^(30*zeta)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 10) (by norm_num))
        (hprod.trans hAPow) (mul_nonneg (rawProduct_nonneg _) (rawProduct_nonneg _)) (by positivity)
    _ = (C*Real.log (N:ℝ)^10)*(N:ℝ)^(30*zeta) := by dsimp [C]; ring
    _ ≤ (N:ℝ)^(1/20-30*zeta)*(N:ℝ)^(30*zeta) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : Real.log (N:ℝ) ^ (10:ℝ) = Real.log (N:ℝ) ^ (10:ℕ) := by
        exact Real.rpow_natCast _ 10
      rw [← he]
      exact hPay
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
end
end ImbalancedChen.P3BActualTwoLongMass

