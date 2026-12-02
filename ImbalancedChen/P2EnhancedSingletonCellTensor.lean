import ImbalancedChen.P2EnhancedSingletonCellGroups
import ImbalancedChen.ActualPrimeFineWordSlotRegrouping
import ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient

/-!
The marked fine-cell coefficient with the manuscript's residual-only
normalization and normalized group convolutions. The squarefree test and
any remaining small-factor test act on the complete rough product.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset
open P5Z.ActualNormalizedPrimeLabelCoefficient
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (primeAPError)
open scoped Classical

/-- The weight of one group, using the product of its label factorials. -/
def singletonGroupGamma (N : ℕ) (τ : ℝ) (word : List ℕ) (n : ℕ) : ℝ :=
  (actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) word) n : ℝ) /
    (actualPrimeFineWordMultiplicity word : ℝ)

private theorem fineMultiplicity_pos (word : List ℕ) :
    (0 : ℝ) < actualPrimeFineWordMultiplicity word := by
  exact_mod_cast (Finset.prod_pos (fun i _ => Nat.factorial_pos (word.count i)) :
    0 < actualPrimeFineWordMultiplicity word)

theorem singletonGroupGamma_abs_le_one {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ) (word : List ℕ) (n : ℕ) :
    |singletonGroupGamma N τ word n| ≤ 1 := by
  let sorted := word.mergeSort (fun a b => decide (a ≥ b))
  let blocks := actualPrimeFineLabelBlocksOfWord sorted
  let B := actualPrimeFineLabelFinset N τ
  have hperm : sorted.Perm word := List.mergeSort_perm _ _
  have horder : sorted.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (r := (· ≥ ·)) _
  have hset : sorted.toFinset = word.toFinset := by
    ext i
    simpa only [List.mem_toFinset] using (hperm.mem_iff : i ∈ sorted ↔ i ∈ word)
  have hmult : actualPrimeFineWordMultiplicity sorted = actualPrimeFineWordMultiplicity word := by
    unfold actualPrimeFineWordMultiplicity
    rw [hset]
    exact prod_congr rfl (fun i _ => congrArg Nat.factorial (hperm.count_eq i))
  have hraw : (actualPrimeTupleCoefficient (actualPrimeSlotBox B sorted) n : ℝ) =
      (actualPrimeTupleCoefficient (actualPrimeSlotBox B word) n : ℝ) := by
    have h := actualPrimeSlotBox_product_sum_perm B hperm (fun m => if m = n then (1 : ℝ) else 0)
    simpa only [actualPrimeTupleCoefficient, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using h
  have hg := gamma_abs_le_one B blocks (fun _ _ _ hp => (mem_actualPrimeFineLabelFinset.mp hp).1)
    ((actualPrimeFineLabelBlocksOfWord_order sorted horder).imp
      (fun h => actualPrimeFineLabelFinset_disjoint hN hτ (Nat.ne_of_gt h))) n
  rw [singletonGroupGamma, ← hraw, ← hmult]
  simpa only [gamma, blocks, actualPrimeFineLabelBlocksOfWord_word,
    actualPrimeFineLabelBlocksOfWord_factorial sorted horder] using hg

private theorem moebius_square_test (H : ℕ → ℝ) (n : ℕ) :
    (ArithmeticFunction.moebius n : ℝ) * ((ArithmeticFunction.moebius n : ℝ) * H n) =
      if Squarefree n then H n else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq (n := n))
  rw [← mul_assoc, ← pow_two]
  by_cases hs : Squarefree n
  · simp only [if_pos hs, Int.cast_pow, Int.cast_one] at h
    rw [h, one_mul, if_pos hs]
  · simp only [if_neg hs, Int.cast_pow, Int.cast_zero] at h
    rw [h, zero_mul, if_neg hs]

/-- Only the ordered residual word contributes the denominator. Each
marked tuple retains its own term, even when another has the same product. -/
theorem marked_residual_word_expansion {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (marks residual : List ℕ) (horder : residual.Pairwise (· ≥ ·)) (c : ℝ) (H : ℕ → ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let F := fun n => if Squarefree n then H n else 0
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod, c * F (ps.prod * r)) =
      ∑ qs ∈ actualPrimeSlotBox B (marks ++ residual),
        (c / (actualPrimeFineWordMultiplicity residual : ℝ)) * F qs.prod := by
  dsimp only
  rw [actualPrimeSlotBox_product_sum_append (actualPrimeFineLabelFinset N τ) marks residual
    (fun n => (c / (actualPrimeFineWordMultiplicity residual : ℝ)) * (if Squarefree n then H n else 0))]
  apply sum_congr rfl
  intro ps _
  have h := actualPrimeFineWord_original_scalar hN hτ residual horder ps.prod c
    (fun r => (ArithmeticFunction.moebius (ps.prod * r) : ℝ) * H (ps.prod * r))
  simp only [moebius_square_test] at h
  rw [← mul_sum, ← mul_sum]
  exact h.symm

/-- The marked coefficient on the same three groups fixed by endpoint
allocation, with scalar `c * M₁ * M₂ * M₃ / Mres`. The complete product
continues to carry squarefreeness and the original modulus test. -/
theorem marked_singleton_cell_tensor {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (D A : ℝ) (upper : ℕ → ℕ) (marks residual selected rest : List ℕ)
    (horder : residual.Pairwise (· ≥ ·)) (hpartition : (selected ++ rest).Perm (marks ++ residual))
    (c : ℝ) (H : ℕ → ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let F := fun n => if Squarefree n then H n else 0
    let g := singletonCellGroups D A upper (marks ++ residual) selected rest
    let T₁ := actualPrimeSlotBox B g.1
    let T₂ := actualPrimeSlotBox B g.2.1
    let T₃ := actualPrimeSlotBox B g.2.2
    let scalar := c / (actualPrimeFineWordMultiplicity residual : ℝ) *
      (actualPrimeFineWordMultiplicity g.1 : ℝ) * (actualPrimeFineWordMultiplicity g.2.1 : ℝ) *
      (actualPrimeFineWordMultiplicity g.2.2 : ℝ)
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod, c * F (ps.prod * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ d ∈ T₃.image List.prod,
        scalar * singletonGroupGamma N τ g.1 a * singletonGroupGamma N τ g.2.1 b *
          singletonGroupGamma N τ g.2.2 d * F (a * b * d) := by
  dsimp only
  let B := actualPrimeFineLabelFinset N τ
  let F := fun n => if Squarefree n then H n else 0
  let g := singletonCellGroups D A upper (marks ++ residual) selected rest
  let C := c / (actualPrimeFineWordMultiplicity residual : ℝ)
  rw [marked_residual_word_expansion hN hτ marks residual horder c H]
  rw [← actualPrimeSlotBox_product_sum_perm B
    (singletonCellGroups_perm D A upper (marks ++ residual) selected rest hpartition) (fun n => C * F n)]
  rw [List.append_assoc]
  rw [actualPrimeSlotBox_product_sum_append B g.1 (g.2.1 ++ g.2.2) (fun n => C * F n)]
  have hright (a : ℕ) := actualPrimeSlotBox_product_sum_append B g.2.1 g.2.2 (fun n => C * F (a * n))
  simp_rw [hright]
  have hraw := actualPrimeTuple_threeGroup_sum_normalized
    (actualPrimeSlotBox B g.1) (actualPrimeSlotBox B g.2.1) (actualPrimeSlotBox B g.2.2) 0 0 0 C F
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, actualNormalizedPrimeTupleCoefficient, div_one] at hraw
  simp only [← mul_assoc]
  rw [hraw]
  have hgamma (word : List ℕ) (n : ℕ) : (actualPrimeTupleCoefficient (actualPrimeSlotBox B word) n : ℝ) =
      (actualPrimeFineWordMultiplicity word : ℝ) * singletonGroupGamma N τ word n := by
    unfold singletonGroupGamma
    field_simp [(fineMultiplicity_pos word).ne']
    rfl
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  rw [hgamma g.1, hgamma g.2.1, hgamma g.2.2]
  ring

private theorem residual_card_eq_word_length {N r : ℕ} {τ : ℝ} {word : List ℕ}
    (hr : r ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) word).filter
      List.SortedGT).image List.prod) : r.primeFactors.card = word.length := by
  obtain ⟨qs, hqs, rfl⟩ := mem_image.mp hr
  obtain ⟨hq, hs⟩ := mem_filter.mp hqs
  have hp := actualPrimeSlotBox_prime (actualPrimeFineLabelFinset N τ) word
    (fun _ _ _ h => (mem_actualPrimeFineLabelFinset.mp h).1) qs hq
  have hperm := Nat.primeFactorsList_unique (rfl : qs.prod = qs.prod) hp
  have heq : qs.toFinset = qs.prod.primeFactorsList.toFinset := by
    ext q
    simpa only [List.mem_toFinset] using (hperm.mem_iff : q ∈ qs ↔ q ∈ qs.prod.primeFactorsList)
  rw [← Nat.toFinset_factors, ← heq, List.toFinset_card_of_nodup hs.nodup]
  exact actualPrimeSlotBox_length _ word qs hq

/-- The actual common small support with its moving native level, and the
long AP test on the complete modulus. -/
def singletonCellSmallTest (N cap X rank : ℕ) (Q w : ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ actualSmallRosserSupport N cap w,
    (if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ)) e
      else actualSmallRosserPlus N cap w (Q / (m : ℝ)) e) *
      (if X < m * e then primeAPError N (m * e) N else 0)

/-- On a fixed cell the residual rank may be used for the original small
parity. The fine-word convolution uses the same moving residual level and
complete-modulus cutoff as `long_remainder_eq_rough_small`. -/
theorem marked_singleton_cell_native_tensor {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (cap X : ℕ) (Q w D A : ℝ) (upper : ℕ → ℕ)
    (marks residual selected rest : List ℕ) (horder : residual.Pairwise (· ≥ ·))
    (hpartition : (selected ++ rest).Perm (marks ++ residual)) (c : ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let g := singletonCellGroups D A upper (marks ++ residual) selected rest
    let scalar := c / (actualPrimeFineWordMultiplicity residual : ℝ) *
      (actualPrimeFineWordMultiplicity g.1 : ℝ) * (actualPrimeFineWordMultiplicity g.2.1 : ℝ) *
      (actualPrimeFineWordMultiplicity g.2.2 : ℝ)
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod,
        c * (if Squarefree (ps.prod * r) then
          singletonCellSmallTest N cap X r.primeFactors.card Q w (ps.prod * r) else 0)) =
      ∑ a ∈ (actualPrimeSlotBox B g.1).image List.prod,
        ∑ b ∈ (actualPrimeSlotBox B g.2.1).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox B g.2.2).image List.prod,
            scalar * singletonGroupGamma N τ g.1 a * singletonGroupGamma N τ g.2.1 b *
              singletonGroupGamma N τ g.2.2 d *
              (if Squarefree (a * b * d) then
                singletonCellSmallTest N cap X residual.length Q w (a * b * d) else 0) := by
  dsimp only
  rw [← marked_singleton_cell_tensor hN hτ D A upper marks residual selected rest horder hpartition c
    (singletonCellSmallTest N cap X residual.length Q w)]
  apply sum_congr rfl
  intro ps _
  apply sum_congr rfl
  intro r hr
  rw [residual_card_eq_word_length hr]

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
