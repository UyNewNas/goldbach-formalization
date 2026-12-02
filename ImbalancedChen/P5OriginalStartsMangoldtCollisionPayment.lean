import ImbalancedChen.P5OriginalStartsMangoldtCollisionInvoice
import ImbalancedChen.P5RoughSquarePowerPayment
import ImbalancedChen.P3BM001ResidueSubpower

/-!
The actual full-von-Mangoldt discrepancy pays the frozen manuscript's
complete-modulus rough-square correction, with the two-divisor fibre
loss and any fixed nonnegative external scalar. The eventual threshold
is chosen before the original smooth parameter and every smaller cap.
This is a collision deletion estimate, not signed PP cancellation.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P5Z.RoughSquareWeightedBudget P5Z.RoughSquarePowerPayment

/-- Every fixed logarithmic accuracy pays the actual discrepancy on the
positive rough-square carrier. The divisor argument is always positive;
the inclusive +1 in the invoice already retains the exact centre. -/
theorem eventually_singletonSmoothMangoldt_roughSquare_logAccuracy
    (eta : ℝ) (heta : 0 < eta) (A : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ (kappa : ℝ) (D : ℕ), D ≤ N →
      K * (∑ q ∈ roughSquareExceptions D ((N : ℝ) ^ eta),
        (q.divisors.card : ℝ) ^ 2 *
          |finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
            (singletonSmoothMangoldtWeight kappa N) N q|) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ A := by
  let delta := eta / 4
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  obtain ⟨C, hC, hdivisor⟩ := Part3.M001.divisor_pow_subpower 2 hdelta
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (6 * K * C) * (Real.log (N : ℝ) ^ A / (N : ℝ) ^ (eta / 2)) < 1 := by
    have ht := (tendsto_nat_log_pow_div_rpow A (by positivity : 0 < eta / 2)).const_mul
      (6 * K * C)
    have ht' : Tendsto (fun N : ℕ =>
        (6 * K * C) * (Real.log (N : ℝ) ^ A / (N : ℝ) ^ (eta / 2)))
        atTop (𝓝 0) := by simpa only [mul_zero] using ht
    exact ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpresieve : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ eta :=
    ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_presieve_kernel_power_payment 1 eta delta
      (by norm_num) heta hdelta, hsmall, hpresieve, hlog]
    with N hbudget hs hw hl
  intro kappa D hDN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith only [hl]
  have hpowpos : 0 < (N : ℝ) ^ (eta / 2) := Real.rpow_pos_of_pos hNpos _
  have hD : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hDN
  have hDpow : (D : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by simpa only [Real.rpow_one] using hD
  let E := roughSquareExceptions D ((N : ℝ) ^ eta)
  let W := fun q : ℕ =>
    2 * (N : ℝ) / (q : ℝ) + 1 + 2 * (N : ℝ) / (Nat.totient q : ℝ)
  have hpoint (q : ℕ) (hq : q ∈ E) :
      (q.divisors.card : ℝ) ^ 2 *
        |finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
          (singletonSmoothMangoldtWeight kappa N) N q| ≤
        (C * (N : ℝ) ^ delta) * W q := by
    obtain ⟨hq1, hqD, _⟩ := mem_roughSquareExceptions.mp hq
    have hqpos : 0 < q := by omega
    have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqD.trans hDN
    have hdiv : (q.divisors.card : ℝ) ^ 2 ≤ C * (N : ℝ) ^ delta :=
      (hdivisor q hqpos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hqN hdelta.le) hC.le)
    exact mul_le_mul hdiv (abs_singletonSmoothMangoldtDiscrepancy_le_collision_invoice kappa N q)
      (abs_nonneg _) (by positivity)
  have hsum : (∑ q ∈ E, W q) ≤
      6 * (N : ℝ) * (N : ℝ) ^ (delta - eta) := by
    calc
      _ ≤ ((D : ℝ) + 2 * (N : ℝ) * logBudget D * (1 + 2 * logBudget D)) /
          ((N : ℝ) ^ eta - 1) :=
        rough_square_kernel_budget D (by linarith only [hw]) (by positivity)
      _ ≤ 2 * ((D : ℝ) + 2 * (N : ℝ)) * (N : ℝ) ^ (delta - eta) :=
        hbudget.2 D (2 * (N : ℝ)) hDpow (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
        linarith only [hD]
  have hpower : (N : ℝ) ^ delta * (N : ℝ) ^ (delta - eta) =
      1 / (N : ℝ) ^ (eta / 2) := by
    rw [← Real.rpow_add hNpos, show delta + (delta - eta) = -(eta / 2) by dsimp only [delta]; ring,
      Real.rpow_neg hNpos.le, one_div]
  have hlast : (6 * K * C) * (N : ℝ) / (N : ℝ) ^ (eta / 2) ≤
      (N : ℝ) / Real.log (N : ℝ) ^ A := by
    have hs' : (6 * K * C) * Real.log (N : ℝ) ^ A ≤ (N : ℝ) ^ (eta / 2) := by
      have hh : ((6 * K * C) * Real.log (N : ℝ) ^ A) / (N : ℝ) ^ (eta / 2) < 1 := by
        simpa only [mul_div_assoc] using hs
      exact ((div_lt_iff₀ hpowpos).mp hh).le.trans_eq (one_mul _)
    apply (div_le_div_iff₀ hpowpos (pow_pos hlogpos A)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs' hNpos.le]
  calc
    _ ≤ K * (∑ q ∈ E, (C * (N : ℝ) ^ delta) * W q) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hK
    _ = K * ((C * (N : ℝ) ^ delta) * ∑ q ∈ E, W q) := by
      congr 1
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ K * ((C * (N : ℝ) ^ delta) *
        (6 * (N : ℝ) * (N : ℝ) ^ (delta - eta))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hK
    _ = (6 * K * C) * (N : ℝ) / (N : ℝ) ^ (eta / 2) := by
      calc
        _ = (6 * K * C) * (N : ℝ) *
            ((N : ℝ) ^ delta * (N : ℝ) ^ (delta - eta)) := by ring
        _ = _ := by rw [hpower]; ring
    _ ≤ _ := hlast

end

end ImbalancedChen.P5OriginalStartsSmoothTail
