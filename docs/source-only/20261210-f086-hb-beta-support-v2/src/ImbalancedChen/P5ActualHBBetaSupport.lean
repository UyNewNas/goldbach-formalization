import ImbalancedChen.P5ActualHBBetaDivisor

namespace ImbalancedChen.P5Z.ActualHBBetaSupport
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBDyadicProductWindow ActualHBMediumBranchPartition
open SmoothChartHBDyadicPartition ActualHBBetaDivisor

/-- The real complementary coefficient is supported in the product
window of the original blocks after deletion of the selected occurrence.
The cap used in beta normalization is no longer a free parameter.
No assertion of a single dyadic beta interval is made. -/
theorem selected_beta_support_bound
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hsel : firstMedium A B bs = some i) (hj : j < 3) :
    let r := 2*(j+1)-1
    let V0 := ((bs.eraseIdx i).map lower).prod
    let T := 2^r * V0
    let L : ℝ := (max 1 (Real.log (T : ℝ))) ^ r
    let betaRaw : ℕ → ℂ := fun m =>
      ∑ qs ∈ factorTuples r m,
        assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs
    let beta : ℕ → ℂ := fun m => betaRaw m / (L : ℂ)
    0 < V0 ∧ 0 < T ∧ 0 < L ∧
      (∀ m, betaRaw m = (L : ℂ) * beta m) ∧
      (∀ m, beta m ≠ 0 → V0 ≤ m ∧ m ≤ T) ∧
      ∀ m : ℕ, ‖beta m‖ ≤ (m.divisors.card : ℝ)^5 := by
  dsimp only
  let r := 2*(j+1)-1
  let V0 := ((bs.eraseIdx i).map lower).prod
  let T := 2^r * V0
  let L : ℝ := (max 1 (Real.log (T : ℝ))) ^ r
  let betaRaw : ℕ → ℂ := fun m =>
    ∑ qs ∈ factorTuples r m,
      assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs
  let beta : ℕ → ℂ := fun m => betaRaw m / (L : ℂ)
  change 0 < V0 ∧ 0 < T ∧ 0 < L ∧
    (∀ m, betaRaw m = (L : ℂ) * beta m) ∧
    (∀ m, beta m ≠ 0 → V0 ≤ m ∧ m ≤ T) ∧
    ∀ m : ℕ, ‖beta m‖ ≤ (m.divisors.card : ℝ)^5
  obtain ⟨hi,_,_⟩ := firstMedium_some hsel
  have hbank : bs ∈ blockWords N (2*(j+1)) := (Finset.mem_filter.mp hret).1
  have hlen := (blockWords_spec N (2*(j+1)) bs hbank).1
  have hlen' : (bs.eraseIdx i).length = r := by
    have hh := List.length_eraseIdx_add_one hi
    dsimp [r]
    omega
  have hV : 0 < V0 := by
    apply List.prod_pos
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact lower_pos b
  have hT : 0 < T := Nat.mul_pos (Nat.pow_pos (by decide)) hV
  obtain ⟨hL, hidentity, hbound⟩ := complement_beta_divisor_bound z y j i T bs hj
  have hsupp : ∀ m, beta m ≠ 0 → V0 ≤ m ∧ m ≤ T := by
    intro m hm
    have hraw : betaRaw m ≠ 0 := by
      intro hz
      apply hm
      change betaRaw m / (L : ℂ) = 0
      rw [hz,zero_div]
    have hex : ∃ qs ∈ factorTuples r m,
        assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs ≠ 0 := by
      by_contra h
      apply hraw
      unfold betaRaw
      apply Finset.sum_eq_zero
      intro qs hqs
      by_contra hne
      exact h ⟨qs,hqs,hne⟩
    obtain ⟨qs,hqs,hne⟩ := hex
    have howns := assigned_nonzero_owns ((roles j).eraseIdx i) (bs.eraseIdx i) qs hne
    have hw := owns_product_window howns
    have hp := (factorTuples_spec r m qs hqs).2.1
    refine ⟨hw.1.trans_eq hp, ?_⟩
    calc
      m = qs.prod := hp.symm
      _ ≤ 2^(bs.eraseIdx i).length * ((bs.eraseIdx i).map lower).prod := hw.2
      _ = T := by rw [hlen']; rfl
  refine ⟨hV,hT,hL,hidentity,hsupp,?_⟩
  intro m
  by_cases hm : beta m = 0
  · calc
      ‖beta m‖ = 0 := congrArg norm hm |>.trans norm_zero
      _ ≤ _ := pow_nonneg (Nat.cast_nonneg _) _
  · exact hbound m (hsupp m hm).2

end
end ImbalancedChen.P5Z.ActualHBBetaSupport
