import ImbalancedChen.P3BActualFarBetaMode

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

/-- Literal complementary coefficient, without a change of carrier. -/
def lowBeta (d : MediumAtom) (T : ℝ) (m : ℕ) : ℂ :=
  if T < ‖d.beta m‖ then 0 else d.beta m

theorem lowBeta_norm_le (d : MediumAtom) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    ‖lowBeta d T m‖ ≤ T := by
  unfold lowBeta
  split_ifs with h
  · simpa using hT
  · exact le_of_not_gt h

theorem beta_sub_high_eq_low (d : MediumAtom) (T : ℝ) (m : ℕ) :
    d.beta m - (highBetaAtom d T).beta m = lowBeta d T m := by
  change d.beta m - (if T < ‖d.beta m‖ then d.beta m else 0) = (if T < ‖d.beta m‖ then 0 else d.beta m)
  split_ifs <;> simp

theorem highFarBetaProduct_eq_restricted (R N q W : ℕ) (d : MediumAtom) (T : ℝ) :
    highFarBetaProduct R N q W d T =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
        d.alpha n * (highBetaAtom d T).beta m * highProductKernel R N q (n*m) := by
  unfold highFarBetaProduct actualProductCoefficient
  change (∑ x ∈ farProductSet d N W, (∑ n ∈ d.alphaCarrier,
    ∑ m ∈ d.betaCarrier with n*m=x, d.alpha n * (highBetaAtom d T).beta m) *
      highProductKernel R N q x) = _
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  simp_rw [ite_mul, zero_mul]
  calc
    _ = ∑ x ∈ farProductSet d N W, if x = n*m then
        d.alpha n*(highBetaAtom d T).beta m*highProductKernel R N q x else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : n*m=x
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      have hmem : n*m ∈ farProductSet d N W ↔ W < Nat.dist (n*m) N := by
        unfold farProductSet
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_image.mpr ⟨(n,m),mem_product.mpr ⟨hn,hm⟩,rfl⟩,h⟩⟩
      by_cases h : W < Nat.dist (n*m) N
      · rw [if_pos (hmem.mpr h),if_pos h]
      · rw [if_neg (fun hm' => h (hmem.mp hm')),if_neg h]

/-- Actual local tail after the three already paid slices, no replacement
of the original signed coefficients or the kernel. -/
theorem highDiscrepancy_sub_paid_eq_low (R N q W : ℕ) (d : MediumAtom) (T : ℝ) :
    highDiscrepancy R N d q - highExactProduct R N q d -
      highNearProduct R N q W d - highFarBetaProduct R N q W d T =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
        d.alpha n * lowBeta d T m * highProductKernel R N q (n*m) := by
  rw [highDiscrepancy_eq_productKernel, highNearProduct_eq_restricted,
    highFarBetaProduct_eq_restricted]
  unfold highExactProduct
  simp only [sum_filter]
  simp_rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  have hnear : n*m ∈ nearProductSet N W ↔ n*m ≠ N ∧ Nat.dist (n*m) N ≤ W := by
    unfold nearProductSet Nat.dist
    simp only [mem_erase,mem_Icc]
    omega
  by_cases he : n*m = N
  · have hn : n*m ∉ nearProductSet N W := fun h => (hnear.mp h).1 he
    have hf : ¬ W < Nat.dist (n*m) N := by simp [he,Nat.dist]
    simp only [if_pos he,if_neg hn,if_neg hf,sub_self]
  · by_cases hf : W < Nat.dist (n*m) N
    · have hn : n*m ∉ nearProductSet N W := fun h => (not_le_of_gt hf) (hnear.mp h).2
      rw [if_neg he,if_neg hn,if_pos hf,if_pos hf,sub_zero,sub_zero]
      rw [← beta_sub_high_eq_low]
      ring
    · have hn : n*m ∈ nearProductSet N W := hnear.mpr ⟨he,le_of_not_gt hf⟩
      simp only [if_neg he,if_pos hn,if_neg hf,sub_zero,sub_self]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
