import ImbalancedChen.P3BPrimeProductSmallTrim
import ImbalancedChen.P5OriginalJointPresievedArithmeticSupport

/-!
`coef:prime-product-insertion` on C's original marked U10/U11 coefficient.
The full `jointSupport` is retained on both sides of the trim comparison.
The original near-cap reserve supplies the size of the nonzero moduli.
-/

namespace ImbalancedChen.Part3.PrimeProductSmallTrim
noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open ImbalancedChen.P5Z
open OriginalJointPresievedCompiler
open OriginalCommonBetaActualParameters
open OriginalJointPresievedArithmeticSupport

/-- The full same-coefficient ALL16 discrepancy can be replaced by the
manuscript's smooth complete-product trim with arbitrary log accuracy. -/
theorem eventually_original_all16_small_trim_log_saving (k A D : ℕ) {κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ (n P : ℕ) (η : ℚ) (ν ε : ℝ)
      (E : ℕ × ℕ → Prop) (W : (Fin k → Fin (P + 1)) → ℝ) (χ : ℝ → ℝ),
      0 < η → 0 < ν → 0 < ε → ε < epsilonBudget n η ν →
      (∀ t ∈ labelledPrimeTuples k P, |W t| ≤ M * Real.log (N : ℝ) ^ D) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, 2 ≤ x → χ x = 1) →
      let w := (N : ℝ) ^ (ν * ε ^ 2)
      let L := (N : ℝ) ^ (ν * ε)
      let Q := jointSupport n N η w E
      let ρ := jointPresievedSigma n N η w L E
      |primeProductSignedError k P N Q ρ W -
        primeProductSignedError k P N Q ρ
          (fun t => W t * χ ((labelledProduct t : ℝ) / (N : ℝ) ^ (1 - κ)))| ≤
        (N : ℝ) / Real.log (N : ℝ) ^ A := by
  filter_upwards [eventually_small_trim_log_saving k A D hκ hM,
    eventually_ge_atTop (2 : ℕ)] with N htrim hN
  intro n P η ν ε E W χ hη hν hε hbudget hW hχ hχone w L Q ρ
  have hN' : 1 < N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hdata (q : ℕ) (hq : q ∈ S) := actual_joint_arithmetic_support
    hN' hη hν hε hbudget E (mem_filter.mp hq).2
  have hS : S ⊆ Ioc 0 N := by
    intro q hq
    have hr : (N : ℝ) ^ (153 / 256 : ℝ) ≤ N :=
      Real.rpow_le_self_of_one_le hNr (by norm_num)
    exact mem_Ioc.mpr ⟨(hdata q hq).1,
      by exact_mod_cast (hdata q hq).2.2.2.2.le.trans hr⟩
  have hsum (V : (Fin k → Fin (P + 1)) → ℝ) :
      primeProductSignedError k P N S ρ V = primeProductSignedError k P N Q ρ V := by
    unfold primeProductSignedError
    apply sum_subset (filter_subset _ _)
    intro q hq hS'
    have hz : ρ q = 0 := by
      by_contra hne
      exact hS' (mem_filter.mpr ⟨hq, hne⟩)
    rw [hz, zero_mul]
  simpa only [hsum] using htrim P S ρ W χ hS (fun q hq => (hdata q hq).2.2.2.1) hW hχ hχone

end
end ImbalancedChen.Part3.PrimeProductSmallTrim
