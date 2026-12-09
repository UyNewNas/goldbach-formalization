import ImbalancedChen.P3BActualFarBetaMode

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators

/-- The actual remaining beta, without a change of carrier or weights. -/
def lowBeta (d : MediumAtom) (T : ℝ) (m : ℕ) : ℂ :=
  if T < ‖d.beta m‖ then 0 else d.beta m

theorem highFarBetaProduct_eq_restricted (R N q W : ℕ) (d : MediumAtom) (T : ℝ) :
    highFarBetaProduct R N q W d T =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
        d.alpha n * (highBetaAtom d T).beta m * highProductKernel R N q (n*m) := by
  unfold highFarBetaProduct actualProductCoefficient
  change (∑ x ∈ farProductSet d N W, (∑ n ∈ d.alphaCarrier,
      ∑ m ∈ d.betaCarrier with n*m = x, d.alpha n * (highBetaAtom d T).beta m) *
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
      by_cases h : n*m = x
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      have hh : n*m ∈ farProductSet d N W ↔ W < Nat.dist (n*m) N := by
        unfold farProductSet
        simp only [mem_filter,mem_image]
        exact ⟨fun h => h.2, fun h => ⟨⟨(n,m),mem_product.mpr ⟨hn,hm⟩,rfl⟩,h⟩⟩
      by_cases h : W < Nat.dist (n*m) N
      · rw [if_pos (hh.mpr h),if_pos h]
      · rw [if_neg (fun hmem => h (hh.mp hmem)),if_neg h]

/-- The previous subtraction definition really is the literal low-beta
far sum. No estimate on its sign or size is assumed. -/
theorem highFarLowBeta_eq_restricted (R N q W : ℕ) (d : MediumAtom) (T : ℝ) :
    highDiscrepancy R N d q - highExactProduct R N q d -
      highNearProduct R N q W d - highFarBetaProduct R N q W d T =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
        d.alpha n * lowBeta d T m * highProductKernel R N q (n*m) := by
  rw [highDiscrepancy_eq_productKernel, highNearProduct_eq_restricted,
    highFarBetaProduct_eq_restricted]
  unfold highExactProduct
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  have hnear : n*m ∈ nearProductSet N W ↔ n*m ≠ N ∧ Nat.dist (n*m) N ≤ W := by
    unfold nearProductSet
    simp only [mem_erase,mem_Icc]
    change (_ ∧ (_ ∧ _)) ↔ (_ ∧ (n*m-N+(N-n*m) ≤ W))
    omega
  simp only [hnear]
  by_cases he : n*m = N
  · simp [he,Nat.dist]
  · by_cases hf : W < Nat.dist (n*m) N
    · simp only [if_neg he, not_le.mpr hf, and_false, if_false, if_pos hf,
        sub_zero, lowBeta, highBetaAtom]
      split_ifs <;> simp
    · have hle := le_of_not_gt hf
      simp [he, hf, hle]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
