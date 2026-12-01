import ImbalancedChen.P2OriginalLowerWRoundedCarrierRegroup

/-!
All actual active small factors of the same rounded lower cell join the
third original group. The complete modulus retains its full Möbius sign.
The original small/rough uniqueness prevents the third attached weight
from gaining multiplicity along a product fibre.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedAttachedRegroup

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label cell «universe»)
open P2LowerFiniteCellBetaCompiler (rho product_unique)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve commonBetaLevel)
open P2LowerRoundedCellCoefficientBinding (rho_eq_of_label_eq)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedCarrierRegroup (carrierGroupCoefficient original_rounded_W_cell_carrier_regroup)
open P2OriginalLowerWRoundedSmallAttachment (active_rounded_rho_small_and_sign)
open Part3.ActualWThreeCapacityRun (wp)
open Part3.ActualWFineWordAdapter (flatten)

/-- The active small factors are read from the same compiled coefficient
on the original cell. The representative has the cell's actual labels. -/
def cellActiveSmall (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau : ℝ) (d : ℕ) : Finset ℕ :=
  (actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N)).filter
    (fun small => rho retain N (commonCap N) (commonPresieve epsilon N) z tau
      (commonBetaLevel epsilon N) (small * d) ≠ 0)

/-- The third group's actual small/rough product fibre. The rough input
to this weight is the group product carrier filtered by the original
compiler carrier. -/
def attachedThirdCoefficient (active rough : Finset ℕ) (T : Finset (List ℕ)) (rank n : ℕ) : ℝ :=
  ∑ p ∈ (active.product rough).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
    actualNormalizedPrimeTupleCoefficient T rank p.2

/-- Cutting one of the original fine groups by the exact rough carrier
preserves its one-bound. -/
theorem carrier_group_coefficient_one_bound (N cap : ℕ) (w z tau : ℝ) (word : List ℕ) (n : ℕ) :
    |carrierGroupCoefficient N cap w z (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word)
      word.length n| ≤ 1 := by
  by_cases hn : n ∈ «universe» N cap w z
  · rw [carrierGroupCoefficient, if_pos hn]
    exact actualPrimeSlotBox_normalized_abs_le_one (actualPrimeFineLabelFinset N tau) word
      (fun _ _ _ hq => (mem_actualPrimeFineLabelFinset.mp hq).1) n
  · simp [carrierGroupCoefficient, hn]

/-- Every modulus supported by the attached third group fits the original
fixed endpoint product multiplied by the actual common beta level. -/
theorem original_rounded_W_third_support_bound (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) {d n : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z) :
    let g := roundedWBins N tau A B C d
    let T := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let rough := (T.image List.prod).filter
      (fun u => u ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    let active := cellActiveSmall retain N epsilon z tau d
    n ∈ (active.product rough).image (fun p : ℕ × ℕ => p.1 * p.2) →
      (n : ℝ) ≤ commonBetaLevel epsilon N *
        wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) g.right := by
  dsimp only
  intro hn
  obtain ⟨⟨s, c⟩, hp, hprod⟩ := Finset.mem_image.mp hn
  obtain ⟨hs, hc⟩ := Finset.mem_product.mp hp
  obtain ⟨hsmall, hactive⟩ := Finset.mem_filter.mp hs
  have hL := (active_rounded_rho_small_and_sign retain N (commonCap N) (commonPresieve epsilon N)
    z tau (commonBetaLevel epsilon N) hsmall hd hactive).1
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
  let word := (roundedWBins N tau A B C d).right
  have hC := actualPrimeSlotBox_prod_le_upper (actualPrimeFineLabelFinset N tau)
    (actualPrimeFineLabelIntegerUpper N tau) word
    (fun _ _ _ hq => actualPrimeFineLabelFinset_le_integerUpper hq) ps hps
  have hC' : (ps.prod : ℝ) ≤ wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) word := by
    have hc' : (ps.prod : ℝ) ≤ ((word.map (actualPrimeFineLabelIntegerUpper N tau)).prod : ℝ) := by
      exact_mod_cast hC
    simpa only [wp, ← actualNatList_cast_prod, List.map_map, Function.comp_def] using hc'
  change ((n : ℕ) : ℝ) ≤ commonBetaLevel epsilon N * wp _ word
  rw [← hprod, Nat.cast_mul]
  exact mul_le_mul hL.le hC' (Nat.cast_nonneg _) ((Nat.cast_nonneg s).trans hL.le)

private theorem attached_third_sum (N cap : ℕ) (w z : ℝ) (active : Finset ℕ)
    (T : Finset (List ℕ)) (rank : ℕ) (H : ℕ → ℝ) :
    let rough := (T.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    let out := (active.product rough).image (fun p : ℕ × ℕ => p.1 * p.2)
    (∑ s ∈ active, ∑ c ∈ T.image List.prod,
      carrierGroupCoefficient N cap w z T rank c * H (s * c)) =
      ∑ n ∈ out, attachedThirdCoefficient active rough T rank n * H n := by
  let rough := (T.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
  let pairs := active.product rough
  let g := fun p : ℕ × ℕ => p.1 * p.2
  let out := pairs.image g
  have hfilter (s : ℕ) :
      (∑ c ∈ T.image List.prod, carrierGroupCoefficient N cap w z T rank c * H (s * c)) =
        ∑ c ∈ rough, actualNormalizedPrimeTupleCoefficient T rank c * H (s * c) := by
    dsimp only [rough]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hu : c ∈ «universe» N cap w z <;> simp [carrierGroupCoefficient, hu]
  calc
    _ = ∑ s ∈ active, ∑ c ∈ rough, actualNormalizedPrimeTupleCoefficient T rank c * H (s * c) := by
      simp_rw [hfilter]
    _ = ∑ p ∈ pairs, actualNormalizedPrimeTupleCoefficient T rank p.2 * H (g p) :=
      (Finset.sum_product active rough
        (fun p : ℕ × ℕ => actualNormalizedPrimeTupleCoefficient T rank p.2 * H (g p))).symm
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := pairs) (t := out)
        (fun p hp => Finset.mem_image_of_mem g hp)
        (fun p => actualNormalizedPrimeTupleCoefficient T rank p.2 * H (g p))]
      apply Finset.sum_congr rfl
      intro n _
      unfold attachedThirdCoefficient
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]

private theorem attached_third_one_bound (N cap : ℕ) (w z tau : ℝ) (active : Finset ℕ)
    (hsmall : active ⊆ actualSmallRosserSupport N cap w) (word : List ℕ) (n : ℕ) :
    let T := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word
    let rough := (T.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    |attachedThirdCoefficient active rough T word.length n| ≤ 1 := by
  let T := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word
  let rough := (T.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
  let fibre := (active.product rough).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)
  change |∑ p ∈ fibre, actualNormalizedPrimeTupleCoefficient T word.length p.2| ≤ 1
  by_cases hne : fibre.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hf : fibre = {p} := by
      ext q
      constructor
      · intro hq
        obtain ⟨hqmem, hqn⟩ := Finset.mem_filter.mp hq
        obtain ⟨hpmem, hpn⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqa, hqr⟩ := Finset.mem_product.mp hqmem
        obtain ⟨hpa, hpr⟩ := Finset.mem_product.mp hpmem
        obtain ⟨hfirst, hsecond⟩ := product_unique N cap w z (hsmall hqa) (Finset.mem_filter.mp hqr).2
          (hsmall hpa) (Finset.mem_filter.mp hpr).2 (hqn.trans hpn.symm)
        exact Finset.mem_singleton.mpr (Prod.ext hfirst hsecond)
      · intro hq
        simpa only [Finset.mem_singleton.mp hq] using hp
    rw [hf, Finset.sum_singleton]
    exact actualPrimeSlotBox_normalized_abs_le_one (actualPrimeFineLabelFinset N tau) word
      (fun _ _ _ hq => (mem_actualPrimeFineLabelFinset.mp hq).1) p.2
  · have he : fibre = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- Sum the exact rounded coefficient on its original cell over the
original common small support. Only active small factors enter the third
product carrier, and its convolution coefficient remains one-bounded. -/
theorem original_rounded_W_all_smalls_regroup
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    let g := roundedWBins N tau A B C d
    let word := (label N tau d).map Int.toNat
    let w := commonPresieve epsilon N
    let cap := commonCap N
    let F := cell N cap w z tau d
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let S := cellActiveSmall retain N epsilon z tau d
    let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    let U₃ := (S.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
    let G := carrierGroupCoefficient N cap w z
    (∀ n, |attachedThirdCoefficient S R₃ T₃ g.right.length n| ≤ 1) ∧
    (∑ s ∈ actualSmallRosserSupport N cap w, ∑ r ∈ F,
      rho retain N cap w z tau (commonBetaLevel epsilon N) (s * r) * H (s * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ U₃,
        ((1 / (actualPrimeFineWordMultiplicity word : ℝ)) * (g.left.length.factorial : ℝ) *
          (g.middle.length.factorial : ℝ) * (g.right.length.factorial : ℝ)) *
        G T₁ g.left.length a * G T₂ g.middle.length b *
        attachedThirdCoefficient S R₃ T₃ g.right.length c *
        ((ArithmeticFunction.moebius (a * b * c) : ℝ) * H (a * b * c)) := by
  let g := roundedWBins N tau A B C d
  let word := (label N tau d).map Int.toNat
  let w := commonPresieve epsilon N
  let cap := commonCap N
  let F := cell N cap w z tau d
  let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
  let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
  let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
  let S := cellActiveSmall retain N epsilon z tau d
  let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
  let U₃ := (S.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
  let G := carrierGroupCoefficient N cap w z
  let beta := rho retain N cap w z tau (commonBetaLevel epsilon N)
  let scalar : ℝ := (1 / (actualPrimeFineWordMultiplicity word : ℝ)) *
    (g.left.length.factorial : ℝ) * (g.middle.length.factorial : ℝ) * (g.right.length.factorial : ℝ)
  let signed := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) * H n
  have hsmall : S ⊆ actualSmallRosserSupport N cap w := fun _ hs => (Finset.mem_filter.mp hs).1
  refine ⟨fun n => attached_third_one_bound N cap w z tau S hsmall g.right n, ?_⟩
  have hinactive (s : ℕ) (hs : s ∈ actualSmallRosserSupport N cap w) (hz : beta (s * d) = 0) :
      (∑ r ∈ F, beta (s * r) * H (s * r)) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hr
    have heq : beta (s * r) = beta (s * d) :=
      rho_eq_of_label_eq retain N cap w z tau (commonBetaLevel epsilon N) hs hu hd hl
    rw [heq, hz, zero_mul]
  have hdrop : (∑ s ∈ actualSmallRosserSupport N cap w, ∑ r ∈ F, beta (s * r) * H (s * r)) =
      ∑ s ∈ S, ∑ r ∈ F, beta (s * r) * H (s * r) := by
    dsimp only [S, cellActiveSmall]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s hs
    change _ = if beta (s * d) ≠ 0 then _ else 0
    by_cases hz : beta (s * d) = 0
    · rw [if_neg (not_not_intro hz)]
      exact hinactive s hs hz
    · rw [if_pos hz]
  have hfixed (s : ℕ) (hs : s ∈ S) : (∑ r ∈ F, beta (s * r) * H (s * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ T₃.image List.prod,
        scalar * G T₁ g.left.length a * G T₂ g.middle.length b * G T₃ g.right.length c *
          signed (s * (a * b * c)) :=
    original_rounded_W_cell_carrier_regroup retain hN epsilon z tau A B C htau
      (hsmall hs) hd (Finset.mem_filter.mp hs).2 hperm H
  have hsums : (∑ s ∈ S, ∑ r ∈ F, beta (s * r) * H (s * r)) =
      ∑ s ∈ S, ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ T₃.image List.prod,
        scalar * G T₁ g.left.length a * G T₂ g.middle.length b * G T₃ g.right.length c *
          signed (s * (a * b * c)) := Finset.sum_congr rfl hfixed
  rw [hdrop, hsums, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let factor := scalar * G T₁ g.left.length a * G T₂ g.middle.length b
  have hpull : (∑ s ∈ S, ∑ c ∈ T₃.image List.prod,
      factor * G T₃ g.right.length c * signed (s * (a * b * c))) =
      factor * ∑ s ∈ S, ∑ c ∈ T₃.image List.prod, G T₃ g.right.length c * signed (a * b * (s * c)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [show s * (a * b * c) = a * b * (s * c) by ring, mul_assoc]
  change (∑ s ∈ S, ∑ c ∈ T₃.image List.prod,
      factor * G T₃ g.right.length c * signed (s * (a * b * c))) =
      ∑ n ∈ U₃, factor * attachedThirdCoefficient S R₃ T₃ g.right.length n * signed (a * b * n)
  rw [hpull, attached_third_sum N cap w z S T₃ g.right.length (fun n => signed (a * b * n)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [factor, R₃, mul_assoc]

end

end ImbalancedChen.P2OriginalLowerWRoundedAttachedRegroup
