import ImbalancedChen.P2OriginalLowerWRoundedSmallAttachment
import ImbalancedChen.P2LowerCanonicalRetainedTrace

/-!
An active original lower W cell has a single fixed small factor, and its
physical coefficient is the full Möbius sign on the actual rough cell.
The original repeated-label factorial and all three group normalizations
are used once. The literal rough-cell cutoff is kept in the product test.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedSignedRegroup

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label primeLabel cell «universe»)
open P2LowerCapPlanIntegerRetention (coordinate)
open P2LowerFiniteCellBetaCompiler (rho)
open P2LowerCanonicalRetainedTrace (canonical_subword_of_universe)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve commonBetaLevel)
open P2LowerRoundedCellCoefficientBinding (rho_eq_of_label_eq)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedGroups (original_rough_modulus_mem_fine_box)
open P2OriginalLowerWRoundedSmallAttachment (active_rounded_rho_small_and_sign)
open Part3.ActualWFineWordAdapter (flatten)

private theorem original_rounded_word_order {N d : ℕ} (hN : 1 < (N : ℝ))
    {tau : ℝ} (htau : 0 < tau) :
    ((label N tau d).map Int.toNat).Pairwise (· ≥ ·) := by
  let word := d.primeFactorsList.reverse
  have hsort : word.Pairwise (· ≥ ·) := (Nat.primeFactorsList_sorted d).reverse.pairwise
  change ((word.map (primeLabel N tau)).map Int.toNat).Pairwise (· ≥ ·)
  rw [List.map_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < word.length := by simpa only [List.length_map] using hi
  have hj' : j < word.length := by simpa only [List.length_map] using hj
  have hle := (List.pairwise_iff_getElem.mp hsort) i j hi' hj' hij
  have hpos : (0 : ℝ) < (word[j] : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp (List.getElem_mem hj'))).pos
  have hcoord : coordinate N word[j] ≤ coordinate N word[i] :=
    div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hle)) (Real.log_pos hN).le
  have hf : primeLabel N tau word[j] ≤ primeLabel N tau word[i] :=
    Int.floor_mono (div_le_div_of_nonneg_right hcoord htau.le)
  have ht : (primeLabel N tau word[j]).toNat ≤ (primeLabel N tau word[i]).toNat := by omega
  simpa only [List.getElem_map, Function.comp_def] using ht

private theorem actual_cell_subset_sorted_products {N cap d : ℕ} {w z tau : ℝ}
    (hN : 1 < (N : ℝ)) (htau : 0 < tau) :
    cell N cap w z tau d ⊆ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      ((label N tau d).map Int.toNat)).filter List.SortedGT).image List.prod := by
  intro r hr
  obtain ⟨hu, hlabel⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsub, hprod⟩ := canonical_subword_of_universe N cap w z hu
  have hstrict := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hweak : r.primeFactorsList.reverse.Pairwise (· ≥ ·) := hstrict.imp (fun h => h.le)
  have hnodup : r.primeFactorsList.reverse.Nodup := hstrict.imp (fun h => ne_of_gt h)
  have hsort := hweak.sortedGE.sortedGT_of_nodup hnodup
  have hbox := original_rough_modulus_mem_fine_box hN htau hu
  rw [hlabel] at hbox
  exact Finset.mem_image.mpr ⟨r.primeFactorsList.reverse, Finset.mem_filter.mpr ⟨hbox, hsort⟩, hprod⟩

/-- Exact finite signed regrouping of the active original rounded lower
cell at fixed small factor. The groups are the output of the same W run;
the test on their product retains the literal original rough cell. -/
theorem original_rounded_W_cell_signed_regroup
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {small d : ℕ}
    (hs : small ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N))
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hactive : rho retain N (commonCap N) (commonPresieve epsilon N) z tau
      (commonBetaLevel epsilon N) (small * d) ≠ 0)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    let g := roundedWBins N tau A B C d
    let word := (label N tau d).map Int.toNat
    let F := cell N (commonCap N) (commonPresieve epsilon N) z tau d
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    (∑ r ∈ F, rho retain N (commonCap N) (commonPresieve epsilon N) z tau
        (commonBetaLevel epsilon N) (small * r) * H (small * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ T₃.image List.prod,
        ((1 / (actualPrimeFineWordMultiplicity word : ℝ)) * (g.left.length.factorial : ℝ) *
          (g.middle.length.factorial : ℝ) * (g.right.length.factorial : ℝ)) *
        actualNormalizedPrimeTupleCoefficient T₁ g.left.length a *
        actualNormalizedPrimeTupleCoefficient T₂ g.middle.length b *
        actualNormalizedPrimeTupleCoefficient T₃ g.right.length c *
        ((ArithmeticFunction.moebius (small * (a * b * c)) : ℝ) *
          if a * b * c ∈ F then H (small * (a * b * c)) else 0) := by
  let g := roundedWBins N tau A B C d
  let word := (label N tau d).map Int.toNat
  let F := cell N (commonCap N) (commonPresieve epsilon N) z tau d
  let beta := rho retain N (commonCap N) (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  let slots := actualPrimeFineLabelFinset N tau
  let T := actualPrimeSlotBox slots word
  let Q := (T.filter List.SortedGT).image List.prod
  let scalar : ℝ := 1 / (actualPrimeFineWordMultiplicity word : ℝ)
  let G := fun r : ℕ => if r ∈ F then H (small * r) else 0
  let signed := fun r : ℕ => (ArithmeticFunction.moebius (small * r) : ℝ) * G r
  have hconst (r : ℕ) (hr : r ∈ F) : beta (small * r) =
      (ArithmeticFunction.moebius (small * r) : ℝ) := by
    obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hr
    have hsame := rho_eq_of_label_eq retain N (commonCap N) (commonPresieve epsilon N)
      z tau (commonBetaLevel epsilon N) hs hu hd hl
    have ha : beta (small * r) ≠ 0 := by
      unfold beta
      rwa [hsame]
    exact (active_rounded_rho_small_and_sign retain N (commonCap N) (commonPresieve epsilon N)
      z tau (commonBetaLevel epsilon N) hs hu ha).2
  have hsub : F ⊆ Q := actual_cell_subset_sorted_products hN htau
  have hrestrict : Q.filter (fun r => r ∈ F) = F := by
    ext r
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨hsub hr, hr⟩⟩
  have hsum : (∑ r ∈ F, beta (small * r) * H (small * r)) = ∑ r ∈ Q, signed r := by
    calc
      _ = ∑ r ∈ F, (ArithmeticFunction.moebius (small * r) : ℝ) * H (small * r) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hconst r hr]
      _ = ∑ r ∈ Q, signed r := by
        rw [← hrestrict, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r ∈ F <;> simp [signed, G, hr]
  have hNat : 1 ≤ N := by exact_mod_cast hN.le
  have hsource : scalar * ∑ ps ∈ T, signed ps.prod = ∑ r ∈ Q, signed r := by
    simpa only [one_mul] using actualPrimeFineWord_original_scalar hNat htau.le word
      (original_rounded_word_order hN htau) small 1 G
  calc
    _ = ∑ r ∈ Q, signed r := hsum
    _ = scalar * ∑ ps ∈ T, signed ps.prod := hsource.symm
    _ = ∑ ps ∈ T, scalar * signed ps.prod := Finset.mul_sum _ _ _
    _ = ∑ ps ∈ actualPrimeSlotBox slots (flatten g), scalar * signed ps.prod :=
      (actualPrimeSlotBox_product_sum_perm slots hperm (fun n => scalar * signed n)).symm
    _ = _ := by
      rw [flatten, List.append_assoc, actualPrimeSlotBox_product_sum_append slots g.left
        (g.middle ++ g.right) (fun n => scalar * signed n)]
      have hright (a : ℕ) := actualPrimeSlotBox_product_sum_append slots g.middle g.right
        (fun n => scalar * signed (a * n))
      simp_rw [hright]
      simpa only [mul_assoc] using actualPrimeTuple_threeGroup_sum_normalized
        (actualPrimeSlotBox slots g.left) (actualPrimeSlotBox slots g.middle)
        (actualPrimeSlotBox slots g.right) g.left.length g.middle.length g.right.length scalar signed

end

end ImbalancedChen.P2OriginalLowerWRoundedSignedRegroup
