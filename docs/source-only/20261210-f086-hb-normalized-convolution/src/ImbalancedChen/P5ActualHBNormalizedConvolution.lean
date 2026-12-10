import ImbalancedChen.P5ActualHBComplementFibres

namespace ImbalancedChen.P5Z.ActualHBNormalizedConvolution
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition SmoothChartHBDyadicPartition
open ActualHBSelectedMediumRole ActualHBSelectedLogNormalization
open ActualHBComplementFibres
open ImbalancedChen.Part3

/-- The actual selected coefficient is normalized in the literal
convolution, with its positive logarithmic scalar outside the full sum.
All three roles retain their own real interval and signed rough slot.
The complementary coefficient is unchanged. -/
theorem selected_normalized_convolution
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) :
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
      0 < L ∧ (∀ p : ℕ, ‖alpha p‖ ≤ 1) ∧
      (∀ p : ℕ, blockValue z y role bs[i] p = (L : ℂ) * alpha p) ∧
      ∀ n : ℕ, blockCoefficient z y j n bs =
        (L : ℂ) * (∑ d ∈ n.divisorsAntidiagonal, alpha d.1 *
          (∑ qs ∈ factorTuples (2*(j+1)-1) d.2,
            assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs)) := by
  obtain ⟨hi,hr,k,hk,_,hcoeff⟩ := selected_medium_role_interval hret hA hsel
  obtain ⟨hi',hr',k',hk',_,hlog,hprofile,hnorm⟩ := selected_log_normalization hret hA hsel
  have hkk : k' = k := by
    have hh : Block.dyadic k' = Block.dyadic k := hk'.symm.trans hk
    exact Block.dyadic.inj hh
  subst k'
  obtain ⟨hi'',hr'',hconv⟩ := selected_actual_convolution hret hA hsel
  refine ⟨hi,hr,k,hk,?_⟩
  dsimp only
  generalize hrole : (roles j)[i] = role
  cases role with
  | mobius =>
    simp only [if_neg (show Role.mobius ≠ Role.logarithm by decide)]
    refine ⟨zero_lt_one,?_,?_,?_⟩
    · intro p
      split_ifs
      · exact roughMoebiusSlot_norm_le z p
      · simp
    · intro p
      simpa only [Complex.ofReal_one,one_mul,hrole] using hcoeff p
    · intro n
      rw [hconv n,Complex.ofReal_one,one_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [hcoeff d.1,hrole]
  | one =>
    simp only [if_neg (show Role.one ≠ Role.logarithm by decide)]
    refine ⟨zero_lt_one,?_,?_,?_⟩
    · intro p
      split_ifs
      · exact roughOneSlot_norm_le z p
      · simp
    · intro p
      simpa only [Complex.ofReal_one,one_mul,hrole] using hcoeff p
    · intro n
      rw [hconv n,Complex.ofReal_one,one_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [hcoeff d.1,hrole]
  | logarithm =>
    simp only [if_true]
    refine ⟨hlog,?_,?_,?_⟩
    · intro p
      split_ifs with hp
      · rw [norm_mul]
        exact (mul_le_mul (hprofile p hp.1 hp.2) (roughOneSlot_norm_le z p)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp
    · intro p
      simpa only [hrole] using hnorm hrole p
    · intro n
      rw [hconv n,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [hnorm hrole d.1,mul_assoc]

end
end ImbalancedChen.P5Z.ActualHBNormalizedConvolution
