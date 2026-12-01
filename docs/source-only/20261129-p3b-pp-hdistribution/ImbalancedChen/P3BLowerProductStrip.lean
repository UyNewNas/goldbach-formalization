import ImbalancedChen.P4BPhysicalProductOuterRamp
import Mathlib.Tactic

/-!
# Physical lower-product wall: unconditional finite counting bound

No use of P3 spectral analysis, sieve weights or external axioms.
The literal lower-product strip has product <= original real cutoff.
Ordered prime-factor uniqueness makes the labelled carrier at most
two-to-one under the complete-product map (the diagonal is one).
-/

namespace ImbalancedChen.P3BLowerProductStrip
noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry

theorem lower_product_strip_product_le_cutoff
    {b T width : ℝ} {N : ℕ}
    (hN : (1 : ℝ) < N) (hT : 0 < T)
    {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ physicalPairArithmeticStrip b N T width (2 : Fin 4)) :
    (labelledProduct t : ℝ) ≤ T := by
  have htPrime : t ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp ht).1
  have hmargin := (Finset.mem_filter.mp ht).2.2
  rw [physicalPairMargins_eq_original_of_ne_upper b T N t
    (by decide : (2 : Fin 4) ≠ 3)] at hmargin
  change Real.log ((t 0).val : ℝ) / Real.log (N : ℝ) +
    Real.log ((t 1).val : ℝ) / Real.log (N : ℝ) -
    Real.log T / Real.log (N : ℝ) ≤ 0 at hmargin
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN
  have hdiv :
      (Real.log ((t 0).val : ℝ) + Real.log ((t 1).val : ℝ)) /
        Real.log (N : ℝ) ≤ Real.log T / Real.log (N : ℝ) := by
    rw [add_div]
    linarith only [hmargin]
  have hlogs : Real.log ((t 0).val : ℝ) +
      Real.log ((t 1).val : ℝ) ≤ Real.log T := by
    calc
      _ ≤ (Real.log T / Real.log (N : ℝ)) * Real.log (N : ℝ) :=
        (div_le_iff₀ hlogN).mp hdiv
      _ = _ := by field_simp [ne_of_gt hlogN]
  obtain ⟨hr,hq⟩ := labelled_prime_pair_pos htPrime
  rw [labelledProduct_eq_pairProduct, Nat.cast_mul]
  apply (Real.log_le_log_iff (mul_pos hr hq) hT).mp
  rw [Real.log_mul hr.ne' hq.ne']
  exact hlogs

/-- Count every ordered prime-factor pair at most twice, including
equal primes, with no extra factor from the full labelled product. -/
theorem lower_product_strip_card_le_two_ceil
    {b T width : ℝ} {N : ℕ}
    (hN : (1 : ℝ) < N) (hT : 0 < T) :
    (physicalPairArithmeticStrip b N T width (2 : Fin 4)).card ≤
      2 * (Nat.ceil T + 1) := by
  classical
  let S := physicalPairArithmeticStrip b N T width (2 : Fin 4)
  let f : (Fin 2 → Fin (N + 1)) → ℕ × Bool := fun t =>
    (labelledProduct t, decide ((tuplePair t).1 ≤ (tuplePair t).2))
  have hmaps : Set.MapsTo f ↑S
      ↑((Finset.range (Nat.ceil T + 1)).product (Finset.univ : Finset Bool)) := by
    intro t ht
    change t ∈ S at ht
    change f t ∈ (Finset.range (Nat.ceil T + 1)).product
      (Finset.univ : Finset Bool)
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hprodR := lower_product_strip_product_le_cutoff hN hT ht
      have hceil : (labelledProduct t : ℝ) ≤ (Nat.ceil T : ℝ) :=
        hprodR.trans (Nat.le_ceil T)
      have hceilN : labelledProduct t ≤ Nat.ceil T := by exact_mod_cast hceil
      exact Nat.lt_succ_iff.mpr hceilN
    · exact Finset.mem_univ _
  have hinj : Set.InjOn f ↑S := by
    intro t ht u hu hEq
    change t ∈ S at ht
    change u ∈ S at hu
    have hpT : t ∈ labelledPrimeTuples 2 N := (Finset.mem_filter.mp ht).1
    have hpU : u ∈ labelledPrimeTuples 2 N := (Finset.mem_filter.mp hu).1
    have hpt : ∀ i : Fin 2, Nat.Prime (t i).val :=
      (Finset.mem_filter.mp hpT).2
    have hpu : ∀ i : Fin 2, Nat.Prime (u i).val :=
      (Finset.mem_filter.mp hpU).2
    have heq : (tuplePair t).1 * (tuplePair t).2 =
        (tuplePair u).1 * (tuplePair u).2 := by
      simpa only [f, labelledProduct_eq_pairProduct] using congrArg Prod.fst hEq
    have hBool : decide ((tuplePair t).1 ≤ (tuplePair t).2) =
        decide ((tuplePair u).1 ≤ (tuplePair u).2) :=
      congrArg Prod.snd hEq
    by_cases horderT : (tuplePair t).1 ≤ (tuplePair t).2
    · have horderU : (tuplePair u).1 ≤ (tuplePair u).2 := by
        by_contra hn
        simp [horderT, hn] at hBool
      obtain ⟨h0,h1⟩ :=
        ordered_prime_factors_unique (hpt 0) (hpt 1)
          (hpu 0) (hpu 1) horderT horderU heq
      exact tuplePair_injective N (Prod.ext h0 h1)
    · have horderU : ¬ (tuplePair u).1 ≤ (tuplePair u).2 := by
        intro huOrder
        simp [horderT, huOrder] at hBool
      have horderT' : (tuplePair t).2 ≤ (tuplePair t).1 :=
        (Nat.lt_of_not_ge horderT).le
      have horderU' : (tuplePair u).2 ≤ (tuplePair u).1 :=
        (Nat.lt_of_not_ge horderU).le
      have heq' : (tuplePair t).2 * (tuplePair t).1 =
          (tuplePair u).2 * (tuplePair u).1 := by
        calc
          _ = (tuplePair t).1 * (tuplePair t).2 := Nat.mul_comm _ _
          _ = _ := heq
          _ = _ := Nat.mul_comm _ _
      obtain ⟨h1,h0⟩ :=
        ordered_prime_factors_unique (hpt 1) (hpt 0)
          (hpu 1) (hpu 0) horderT' horderU' heq'
      exact tuplePair_injective N (Prod.ext h0 h1)
  have hcard : S.card ≤
      ((Finset.range (Nat.ceil T + 1)).product (Finset.univ : Finset Bool)).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  simpa [S, Finset.card_product, Nat.mul_comm] using hcard

end
end ImbalancedChen.P3BLowerProductStrip

#print axioms ImbalancedChen.P3BLowerProductStrip.lower_product_strip_product_le_cutoff
#print axioms ImbalancedChen.P3BLowerProductStrip.lower_product_strip_card_le_two_ceil

