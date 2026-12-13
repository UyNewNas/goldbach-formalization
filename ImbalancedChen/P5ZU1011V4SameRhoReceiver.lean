import ImbalancedChen.P5ZU1011V4UnsiftedNonunit
import ImbalancedChen.P5ZU1011V4MarkedProductWeight
import ImbalancedChen.P5zPositiveFamilyBudget

/-! F086 V4: apply the existing finite positive-family receiver to the
literal corrected nonunit labels. The pointwise majorant is an explicit
premise, not a new axiom or an assertion that the full upper rho is ready.
SOURCE_ONLY until strict compilation and kernel replay. -/
namespace ImbalancedChen.P5U1011JointOverlap
noncomputable section
open Classical
open scoped BigOperators

theorem nonunitCount_le_labelledPrimeMass (N : ℕ) (S : Finset P5U10OriginalMean.Label) :
    subcarrierNonunitCount N S ≤
      p5z_labelledPrimeMass (unsiftedNonunitLabels N S)
        markedNonunitProduct (fun _ => 1) N := by
  rw [subcarrier_nonunit_eq_prime_filtered_mass]
  unfold p5z_labelledPrimeMass
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hs,hprime⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hs,markedNonunitProduct_lt hs,
    (mem_chenAdditivePrimeCarrier.mp hprime).2.1⟩

theorem nonunitCount_le_same_rho_budget (N z : ℕ) (S : Finset P5U10OriginalMean.Label)
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (hmajor : ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N z) then (1 : ℝ) else 0) ≤
        physicalDivisorSum Q rho n) :
    subcarrierNonunitCount N S ≤
      ((unsiftedNonunitLabels N S).card : ℝ) * physicalDensitySum Q rho +
        p5z_labelledCoprimeCorrection (unsiftedNonunitLabels N S)
          markedNonunitProduct (fun _ => 1) Q rho +
        p5z_labelledDistributionError (unsiftedNonunitLabels N S)
          markedNonunitProduct (fun _ => 1) N Q rho +
        p5z_labelledSmallPrimeMass (unsiftedNonunitLabels N S)
          markedNonunitProduct (fun _ => 1) N z := by
  have h := p5z_labelledPrimeMass_le_main_add_errors
    (unsiftedNonunitLabels N S) markedNonunitProduct (fun _ => 1)
    N z Q rho (fun _ _ => zero_le_one)
    (fun _ hl => (markedNonunitProduct_lt hl).le) hmajor
  have hm : p5z_labelledMass (unsiftedNonunitLabels N S) (fun _ => 1) =
      ((unsiftedNonunitLabels N S).card : ℝ) := by
    simp [p5z_labelledMass]
  rw [hm] at h
  exact (nonunitCount_le_labelledPrimeMass N S).trans h

end
end ImbalancedChen.P5U1011JointOverlap
