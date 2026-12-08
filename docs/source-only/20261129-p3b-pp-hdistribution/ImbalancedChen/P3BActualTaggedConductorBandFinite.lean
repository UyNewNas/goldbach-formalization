import ImbalancedChen.P3BActualTaggedHighConductorShell
import Batteries.Tactic.OpenPrivate

/-! The conductor band of the original high discrepancy on an independent
full physical-modulus pool. The two original amplitudes and their energy
bounds are retained. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open P3BSubhalfHighGlobal
open scoped BigOperators
open private high_index_in_shell log2_mono_of_le from ImbalancedChen.P3BSubhalfHighGlobal
open private high_shell_energy_le_four_terms from ImbalancedChen.P3BActualTaggedHighConductorShell

/-- Subtracting the higher conductor cutoff retains exactly the original
characters between the two cutoffs, with the original phase and amplitudes. -/
theorem highDiscrepancy_sub_eq_band (R D N : ℕ) (d : MediumAtom) (q : ℕ)
    (hRD : R ≤ D) :
    highDiscrepancy R N d q - highDiscrepancy D N d q =
      (∑ χ ∈ (nonprincipalCharacters q).filter
          (fun χ => R < χ.conductor ∧ χ.conductor ≤ D),
        χ (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q χ *
          bdhAmplitude d.betaCarrier d.beta 1 q χ) / (q.totient : ℂ) := by
  unfold highDiscrepancy
  rw [← sub_div]
  congr 1
  simp only [nonprincipalCharacters, sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases hR : R < χ.conductor
  · by_cases hD : χ.conductor ≤ D
    · have hD' : ¬D < χ.conductor := not_lt.mpr hD
      simp only [hR, hD, hD', and_self, if_true, if_false, sub_zero]
    · have hD' : D < χ.conductor := Nat.lt_of_not_ge hD
      simp only [hR, hD, hD', and_false, if_true, if_false, sub_self]
  · have hD : ¬D < χ.conductor := fun h => hR (lt_of_le_of_lt hRD h)
    simp only [hR, hD, false_and, if_false, sub_self]

private theorem conductor_band_chars_le_shells (q R D : ℕ) (hR : 2 ≤ R)
    (f : DirichletCharacter ℂ q → ℝ) (hf : ∀ χ, 0 ≤ f χ) :
    (∑ χ ∈ (nonprincipalCharacters q).filter
        (fun χ => R < χ.conductor ∧ χ.conductor ≤ D), f χ) ≤
      ∑ j ∈ shellBank D R, ∑ χ ∈ shellChars q j, f χ := by
  have hmaps (χ : DirichletCharacter ℂ q)
      (hχ : χ ∈ (nonprincipalCharacters q).filter
        (fun χ => R < χ.conductor ∧ χ.conductor ≤ D)) :
      χ.conductor.log2 ∈ shellBank D R := by
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hχ
    have hc0 : χ.conductor ≠ 0 := by omega
    have hlow : 2 ≤ dyadic χ.conductor.log2 := by
      have hh := Nat.lt_log2_self (n := χ.conductor)
      rw [pow_succ] at hh
      unfold dyadic
      by_contra h
      have : 2 ^ χ.conductor.log2 ≤ 1 := by omega
      omega
    have hbase : dyadic χ.conductor.log2 ≤ χ.conductor := Nat.log2_self_le hc0
    have htwo : χ.conductor < 2 * dyadic χ.conductor.log2 := by
      have hh := Nat.lt_log2_self (n := χ.conductor)
      simpa [dyadic, pow_succ, mul_comm] using hh
    refine mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (log2_mono_of_le hhi)), hlow, hbase.trans hhi, ?_⟩
    omega
  rw [← sum_fiberwise_of_maps_to
    (s := (nonprincipalCharacters q).filter
      (fun χ => R < χ.conductor ∧ χ.conductor ≤ D))
    (t := shellBank D R) (g := fun χ => χ.conductor.log2) hmaps f]
  apply sum_le_sum
  intro j _
  apply sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    obtain ⟨hband, hindex⟩ := mem_filter.mp hχ
    have hhigh : χ ∈ highChars q R :=
      mem_filter.mpr ⟨(mem_filter.mp hband).1, (mem_filter.mp hband).2.1⟩
    rw [← hindex]
    exact high_index_in_shell hhigh
  · exact fun χ _ _ => hf χ

/-- The original conductor band is paid over the full physical pool up to
Q. Only the conductor shell bank ends at D; Q and D are independent. -/
theorem highDiscrepancy_sub_norm_sum_le_four_terms (N Q R D U V : ℕ)
    (d : MediumAtom) (Z : ℝ) (hR : 2 ≤ R) (hRD : R ≤ D)
    (ha : d.alphaCarrier ⊆ Icc 1 U) (hb : d.betaCarrier ⊆ Icc 1 V)
    (hZ : 0 ≤ Z)
    (hEa : (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ (U : ℝ))
    (hEb : (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2) ≤ Z^2 * (V : ℝ))
    (hDN : ∀ j ∈ shellBank D R, 2 * dyadic j ≤ N)
    (hV : V ≤ N) (hQ : Q ≤ N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑ q ∈ Icc 1 Q,
      ‖highDiscrepancy R N d q - highDiscrepancy D N d q‖) ≤
      ∑ j ∈ shellBank D R, 2400 * Z * Real.log (N : ℝ)^5 *
        ((U : ℝ) * (V : ℝ) / (dyadic j : ℝ) +
          (U : ℝ) * Real.sqrt (V : ℝ) + (V : ℝ) * Real.sqrt (U : ℝ) +
          (dyadic j : ℝ) * Real.sqrt ((U : ℝ) * (V : ℝ))) := by
  let F (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    ‖bdhAmplitude d.alphaCarrier d.alpha 1 q χ *
      bdhAmplitude d.betaCarrier d.beta 1 q χ‖
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (nonprincipalCharacters q).filter
          (fun χ => R < χ.conductor ∧ χ.conductor ≤ D), F q χ := by
      apply sum_le_sum
      intro q _
      rw [highDiscrepancy_sub_eq_band R D N d q hRD]
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro χ _
      dsimp only [F]
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ *
        ∑ j ∈ shellBank D R, ∑ χ ∈ shellChars q j, F q χ := by
      apply sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left
        (conductor_band_chars_le_shells q R D hR (F q) (fun _ => norm_nonneg _))
        (by positivity)
    _ = ∑ j ∈ shellBank D R, ∑ q ∈ Icc 1 Q,
        (q.totient : ℝ)⁻¹ * ∑ χ ∈ shellChars q j, F q χ := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      exact (actual_high_shell_le_energy d Q (dyadic j) U V
        (mem_filter.mp hj).2.1 ha hb).trans
        (high_shell_energy_le_four_terms d N Q (dyadic j) U V Z
          (mem_filter.mp hj).2.1 (hDN j hj) hV hQ hlog hZ hEa hEb)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
