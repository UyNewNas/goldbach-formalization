import ImbalancedChen.P5ActualHBBetaSupport

namespace ImbalancedChen.P5Z.ActualHBDoubleNormalizedConvolution
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBDyadicProductWindow ActualHBMediumBranchPartition
open SmoothChartHBDyadicPartition ActualHBNormalizedConvolution ActualHBBetaSupport
open ImbalancedChen.Part3

/-- Both normalized factors of the same actual retained HB coefficient.
The beta cap is the actual complementary product window. Neither
normalization scalar is lost; no dyadic or analytic claim is added. -/
theorem selected_double_normalized_convolution
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) (hj : j < 3) :
    ∃ (hi : i < bs.length) (hr : i < (roles j).length) (k : ℕ),
      bs[i] = .dyadic k ∧
      let role := (roles j)[i]
      let L : ℝ := if role = .logarithm then Real.log (((2^(k+1) : ℕ) : ℝ)) else 1
      let alpha : ℕ → ℂ := fun p =>
        match role with
        | .mobius =>
            if (2^k : ℕ) < p ∧ (p : ℝ) ≤ min ((2^(k+1) : ℕ) : ℝ) y
            then roughMoebiusSlot z p else 0
        | .one =>
            if (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
            then roughOneSlot z p else 0
        | .logarithm =>
            if (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
            then ((Real.log (p : ℝ) / Real.log (((2^(k+1) : ℕ) : ℝ))) : ℂ) *
              roughOneSlot z p else 0
      let r := 2*(j+1)-1
      let V0 := ((bs.eraseIdx i).map lower).prod
      let T := 2^r * V0
      let Lb : ℝ := (max 1 (Real.log (T : ℝ))) ^ r
      let beta : ℕ → ℂ := fun m =>
        (∑ qs ∈ factorTuples r m,
          assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs) / (Lb : ℂ)
      0 < L ∧ 0 < Lb ∧ 0 < V0 ∧
      (∀ p : ℕ, ‖alpha p‖ ≤ 1) ∧
      (∀ p : ℕ, blockValue z y role bs[i] p = (L : ℂ) * alpha p) ∧
      (∀ m : ℕ, ‖beta m‖ ≤ (m.divisors.card : ℝ)^5) ∧
      (∀ m, beta m ≠ 0 → V0 ≤ m ∧ m ≤ T) ∧
      ∀ n : ℕ, blockCoefficient z y j n bs =
        ((L : ℂ) * (Lb : ℂ)) *
          (∑ d ∈ n.divisorsAntidiagonal, alpha d.1 * beta d.2) := by
  obtain ⟨hi,hr,k,hk,hLa,ha,hpoint,hconv⟩ :=
    selected_normalized_convolution hret hA hsel
  obtain ⟨hV,hT,hLb,hbeta,hsupp,hbound⟩ :=
    selected_beta_support_bound hret hsel hj
  refine ⟨hi,hr,k,hk,hLa,hLb,hV,ha,hpoint,hbound,hsupp,?_⟩
  intro n
  dsimp only
  rw [hconv n, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hbeta d.2
  dsimp only at hh
  conv_lhs => rw [hh]
  exact mul_left_comm _ _ _

end
end ImbalancedChen.P5Z.ActualHBDoubleNormalizedConvolution
