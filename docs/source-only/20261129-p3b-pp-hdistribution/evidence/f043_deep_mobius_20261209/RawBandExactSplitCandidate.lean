import ImbalancedChen.P3BActualRawBand5978

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology List
open P3BActualMediumFamily P3BActualTwoLongBand5978
open P3BActualTaggedRankTwo P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

/-- Only the proven raw slice is removed; other rows and L<=1 stay unchanged. -/
def paidRawBand5978 {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) : Finset ℕ :=
  if band5978Eligible s.N s.order s.pair ∧ 0 < tau ∧ 1 < L then
    (rawSupport keep s.N cap w z).filter fun q =>
      D < q ∧ (s.N:ℝ)^(5977/10000:ℝ) < (q:ℝ) ∧
      q ≤ ⌊(s.N:ℝ)^(5978/10000:ℝ)⌋₊ ∧
      ∃ xs : List ℕ, xs <+ roughPrimeUniverse s.N cap w z ∧
        Even xs.length ∧ 3 ≤ xs.length ∧ xs.prod = q
  else ∅

def modeHighRawBandComplement {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  modeHighRawBandSlice D s cap w z tau L keep tag
    (P4AUpperTaggedBetaAttachment.support s.N cap w z \
      paidRawBand5978 D s cap w z tau L keep)

/-- Exact partition of the literal original signed mode sum. No asymptotic
or row eligibility hypothesis is needed for this identity. -/
theorem modeHighRawBand_exact_split {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeHighRemainderAbove 0 D s cap w z tau L keep tag =
      modeHighRawBandSlice D s cap w z tau L keep tag
        (paidRawBand5978 D s cap w z tau L keep) +
      modeHighRawBandComplement D s cap w z tau L keep tag := by
  unfold modeHighRawBandComplement modeHighRawBandSlice modeHighRemainderAbove highCellErrorAbove
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro owner ho
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro key hk
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hmem : a*q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z :=
    mem_image.mpr ⟨(a,q),mem_product.mpr ⟨ha,(mem_filter.mp hq).1⟩,rfl⟩
  by_cases h : a*q ∈ paidRawBand5978 D s cap w z tau L keep
  · simp only [h,hmem,mem_sdiff,not_true_eq_false,and_true,and_false,if_false,
      mul_zero,add_zero]
  · simp only [h,hmem,mem_sdiff,not_false_eq_true,and_true,and_false,if_false,
      mul_zero,zero_add]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.modeHighRawBand_exact_split
