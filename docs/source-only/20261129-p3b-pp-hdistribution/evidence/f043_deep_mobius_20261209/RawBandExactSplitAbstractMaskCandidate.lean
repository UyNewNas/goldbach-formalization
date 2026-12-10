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
  unfold modeHighRawBandComplement
  generalize paidRawBand5978 D s cap w z tau L keep = T
  unfold modeHighRawBandSlice modeHighRemainderAbove highCellErrorAbove
  simp only [← mul_add, ← sum_add_distrib]
  apply congrArg (fun v : ℂ => s.modeScalar * v)
  apply sum_congr rfl
  intro owner ho
  apply sum_congr rfl
  intro key hk
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro q hq
  have hmem : a*q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z :=
    mem_image.mpr ⟨(a,q),mem_product.mpr ⟨ha,(mem_filter.mp hq).1⟩,rfl⟩
  by_cases hp : a*q ∈ T
  · have hn : a*q ∉ P4AUpperTaggedBetaAttachment.support s.N cap w z \ T :=
      fun h => (mem_sdiff.mp h).2 hp
    by_cases hc : (s.N:ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
        ∀ j, ¬unitSlotLegal s.N ζ (s.ownerAtom owner) j (a*q)
    · simp only [hc,hp,hn,and_true,and_false,if_true,if_false,
        zero_add,add_zero,mul_zero]
    · simp only [hc,if_false,zero_add,add_zero,mul_zero]
  · have hn : a*q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z \ T :=
      mem_sdiff.mpr ⟨hmem,hp⟩
    by_cases hc : (s.N:ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
        ∀ j, ¬unitSlotLegal s.N ζ (s.ownerAtom owner) j (a*q)
    · simp only [hc,hp,hn,and_true,and_false,if_true,if_false,
        zero_add,add_zero,mul_zero]
    · simp only [hc,if_false,zero_add,add_zero,mul_zero]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.modeHighRawBand_exact_split
