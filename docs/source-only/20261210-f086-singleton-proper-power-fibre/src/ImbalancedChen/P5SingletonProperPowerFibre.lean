import ImbalancedChen.Part3PrimeProductVonMangoldt
import ImbalancedChen.P5U1011SingletonPrimeTrimCharts

/-!
F086 S1, SOURCE_ONLY pending strict compilation.
Exact rank-one counted-side coefficient of the original inclusive product
fibre. Its only consumer is the existing proper-power discrepancy payment.
No new support, amplitude, analytic hypothesis or numerical certificate.
-/
namespace ImbalancedChen.P5Z.SingletonProperPowerFibre

noncomputable section
open Classical
open scoped BigOperators
open Part3 U1011SingletonPrimeTrimCharts

/-- A rank-one complete product has exactly one labelled tuple at each
value in the inclusive cap. The residual coefficient retains the original
trim, normalized Mangoldt weight and proper-power predicate. -/
theorem properPowerResidual_one_eq (N : ℕ) (κ : ℝ) (b : ℕ)
    (hb : b ∈ Finset.range (N+1)) :
    labelledProperPowerResidual 1 N
      (fun p => primeTrim N κ (labelledProduct p : ℝ)) b =
      if properPrimePower b then
        ((primeTrim N κ (b : ℝ) * vonMangoldtOverLog b : ℝ) : ℂ)
      else 0 := by
  let t : Fin 1 → Fin (N+1) := fun _ => ⟨b, Finset.mem_range.mp hb⟩
  have hprod (s : Fin 1 → Fin (N+1)) :
      labelledProduct s = (s 0).val := by
    simp [labelledProduct, Fin.prod_univ_one]
  have hunique (s : Fin 1 → Fin (N+1)) (hs : labelledProduct s = b) :
      s = t := by
    funext i
    apply Fin.ext
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact (hprod s).symm.trans hs
  have htprod : labelledProduct t = b := hprod t
  by_cases hp : properPrimePower b
  · have ht : t ∈ (Finset.univ.filter
        (fun s : Fin 1 → Fin (N+1) =>
          ∃ i : Fin 1, properPrimePower (s i).val)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hp⟩⟩
    rw [if_pos hp, labelledProperPowerResidual, finiteProductMass,
      Finset.sum_eq_single_of_mem t ht]
    · rw [if_pos htprod]
      simp [htprod, labelledVonMangoldtWeight, Fin.prod_univ_one, t]
    · intro s _ hs
      exact if_neg (fun h => hs (hunique s h))
  · rw [if_neg hp, labelledProperPowerResidual, finiteProductMass]
    apply Finset.sum_eq_zero
    intro s hs
    apply if_neg
    intro he
    have hst := hunique s he
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs).2
    rw [hst] at hi
    exact hp hi

end
end ImbalancedChen.P5Z.SingletonProperPowerFibre
