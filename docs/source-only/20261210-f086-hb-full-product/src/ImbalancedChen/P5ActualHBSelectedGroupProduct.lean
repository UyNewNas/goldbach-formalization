import ImbalancedChen.P5ActualHBDoubleNormalizedConvolution

namespace ImbalancedChen.P5Z.ActualHBSelectedGroupProduct
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBDyadicProductWindow ActualHBMediumBranchPartition
open SmoothChartHBDyadicPartition ActualHBDoubleNormalizedConvolution
open ImbalancedChen.Part3

/-- Substitute the selected group's actual normalized convolution into the
literal full product of retained HB chart terms. All unselected groups,
signed scalars, original smooth weights and the complete-product test
remain exact. No claim that the coupled smooth profile is separable. -/
theorem selected_group_product_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι)
    (js : ι → ℕ) (ys Rs : ι → ℝ) (psis : ι → ℝ → ℂ)
    (ws : ι → ℕ → ℂ) (blocks : ι → List Block)
    (P : Finset (ι → ℕ)) (F : ℕ → ℂ)
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) (hj : j < 3)
    (hgroup : js g = j) (hy : ys g = y) (hR : Rs g = R)
    (hpsi : psis g = psi) (hw : ws g = w) (hbs : blocks g = bs) :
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
      0 < L ∧ 0 < Lb ∧
      (∀ p : ℕ, ‖alpha p‖ ≤ 1) ∧
      (∀ m : ℕ, ‖beta m‖ ≤ (m.divisors.card : ℝ)^5) ∧
      (∀ m, beta m ≠ 0 → V0 ≤ m ∧ m ≤ T) ∧
      (∑ p ∈ P, (∏ a : ι,
        scalar (js a) * chartWeight (psis a) (Rs a) (ws a) (p a) *
          blockCoefficient z (ys a) (js a) (p a) (blocks a)) *
        F (∏ a : ι, p a)) =
      ((L : ℂ) * (Lb : ℂ)) *
        ∑ p ∈ P, ∑ d ∈ (p g).divisorsAntidiagonal,
          (alpha d.1 * beta d.2) *
          (scalar j * chartWeight psi R w (p g) *
            (∏ a ∈ Finset.univ.erase g,
              scalar (js a) * chartWeight (psis a) (Rs a) (ws a) (p a) *
                blockCoefficient z (ys a) (js a) (p a) (blocks a)) *
            F (∏ a : ι, p a)) := by
  obtain ⟨hi,hr,k,hk,hLa,hLb,hV,ha,hpoint,hbound,hsupp,hconv⟩ :=
    selected_double_normalized_convolution hret hA hsel hj
  refine ⟨hi,hr,k,hk,hLa,hLb,ha,hbound,hsupp,?_⟩
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ g)]
  rw [hgroup,hy,hR,hpsi,hw,hbs,hconv (p g)]
  -- Distribute both sides over the identical divisor antidiagonal.
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hmul (o c s a b f : ℂ) :
      o * (c * (s * (a * b))) * f = s * ((a * b) * (c * o * f)) := by ring
  exact hmul _ _ _ _ _ _

end
end ImbalancedChen.P5Z.ActualHBSelectedGroupProduct
