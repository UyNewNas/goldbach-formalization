import ImbalancedChen.P5ZU1011V4NonunitRankReceiver
import ImbalancedChen.P5ZU1011V4SameRhoReceiver

/-! F086 V4: transport the physical signed PP term for the original
nonunit mask to the rank-indexed prime words. No licence or error
estimate is asserted here. SOURCE_ONLY. -/
namespace ImbalancedChen.P5U1011JointOverlap
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean

theorem nonunit_cut_signedError_eq_rankSum {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    (Q : Finset ℕ) (rho : ℕ → ℝ) :
    p5z_labelledDistributionError (unsiftedNonunitLabels N S)
      markedNonunitProduct (fun _ => 1) N Q rho =
    ∑ k ∈ Finset.range 12, Part3.primeProductSignedError k N N Q rho
      (nonunitRankWeight N S k) := by
  classical
  simp_rw [← p5z_labelledDistributionError_eq_primeProductSignedError]
  unfold p5z_labelledDistributionError
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hcong :
      (∑ k ∈ Finset.range 12,
        p5z_labelledCongruenceMass (Part3.labelledPrimeTuples k N)
          Part3.labelledProduct (nonunitRankWeight N S k) N q) =
      p5z_labelledCongruenceMass (unsiftedNonunitLabels N S)
        markedNonunitProduct (fun _ => 1) N q := by
    simpa only [p5z_labelledCongruenceMass, mul_ite, mul_one, mul_zero] using
      (nonunitRankWeight_product_sum hN hS
        (fun m => if Nat.ModEq q m N then (1 : ℝ) else 0))
  have hcop :
      (∑ k ∈ Finset.range 12,
        p5z_labelledCoprimeMass (Part3.labelledPrimeTuples k N)
          Part3.labelledProduct (nonunitRankWeight N S k) q) =
      p5z_labelledCoprimeMass (unsiftedNonunitLabels N S)
        markedNonunitProduct (fun _ => 1) q := by
    simpa only [p5z_labelledCoprimeMass, mul_ite, mul_one, mul_zero] using
      (nonunitRankWeight_product_sum hN hS
        (fun m => if Nat.Coprime m q then (1 : ℝ) else 0))
  rw [hcong, hcop]

theorem nonunitCount_le_same_rho_rank_budget {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    (z : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (hmajor : ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N z) then (1 : ℝ) else 0) ≤
        physicalDivisorSum Q rho n) :
    subcarrierNonunitCount N S ≤
      ((unsiftedNonunitLabels N S).card : ℝ) * physicalDensitySum Q rho +
        p5z_labelledCoprimeCorrection (unsiftedNonunitLabels N S)
          markedNonunitProduct (fun _ => 1) Q rho +
        (∑ k ∈ Finset.range 12, Part3.primeProductSignedError k N N Q rho
          (nonunitRankWeight N S k)) +
        p5z_labelledSmallPrimeMass (unsiftedNonunitLabels N S)
          markedNonunitProduct (fun _ => 1) N z := by
  rw [← nonunit_cut_signedError_eq_rankSum hN hS Q rho]
  exact nonunitCount_le_same_rho_budget N z S Q rho hmajor

end
end ImbalancedChen.P5U1011JointOverlap
