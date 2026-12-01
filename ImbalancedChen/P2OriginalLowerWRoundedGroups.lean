import ImbalancedChen.P2OriginalLowerWRoundedAllocation
import ImbalancedChen.P2LowerCanonicalRetainedTrace

/-!
The canonical prime word of an actual lower rough modulus lies in the
existing fine slot box of its own rounded labels. The fixed W label
partition therefore splits each such modulus with exact multiplication.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedGroups

noncomputable section

open P2LowerFiniteCellRounding (label primeLabel primeLabel_halfopen «universe»)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
open P2LowerCanonicalRetainedTrace (canonical_subword_of_universe)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open Part3.ActualWFineWordAdapter (flatten whole_atom_same_bins)
open Part3.ActualWThreeCapacityRun (wp)

private theorem assigned_prime_in_fine_slot {N p : ℕ} (hN : 1 < (N : ℝ))
    {tau : ℝ} (htau : 0 < tau) (hp : p.Prime) (hcop : ¬ p ∣ N) :
    p ∈ actualPrimeFineLabelFinset N tau (primeLabel N tau p).toNat := by
  let labelInt := primeLabel N tau p
  have hpreal : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hcoord : 0 ≤ coordinate N p :=
    div_nonneg (Real.log_nonneg hpreal) (Real.log_pos hN).le
  have hj : 0 ≤ labelInt := Int.floor_nonneg.mpr (div_nonneg hcoord htau.le)
  have hcast : (labelInt.toNat : ℝ) = (labelInt : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hj
  obtain ⟨hlo, hhi⟩ := primeLabel_halfopen N htau p
  apply mem_actualPrimeFineLabelFinset.mpr
  refine ⟨hp, hcop, ?_, ?_⟩
  · change (N : ℝ) ^ (tau * (labelInt.toNat : ℝ)) ≤ (p : ℝ)
    rw [hcast, mul_comm tau, ← coordinate_power hN hp.pos]
    exact Real.rpow_le_rpow_of_exponent_le hN.le hlo
  · change (p : ℝ) < (N : ℝ) ^ (tau * ((labelInt.toNat : ℝ) + 1))
    rw [hcast, mul_comm tau, ← coordinate_power hN hp.pos]
    exact Real.rpow_lt_rpow_of_exponent_lt hN hhi

private theorem rough_word_in_fine_box {N cap : ℕ} {w z tau : ℝ}
    (hN : 1 < (N : ℝ)) (htau : 0 < tau) (ps : List ℕ)
    (hrough : ∀ p ∈ ps, p ∈ roughPrimeUniverse N cap w z) :
    ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      (ps.map (fun p => (primeLabel N tau p).toNat)) := by
  induction ps with
  | nil => simp [actualPrimeSlotBox]
  | cons p ps ih =>
      have hp := hrough p (List.mem_cons_self)
      have hmem := assigned_prime_in_fine_slot hN htau (mem_roughPrimeUniverse_prime hp)
        (mem_roughPrimeUniverse_not_dvd hp)
      have htail := ih fun q hq => hrough q (List.mem_cons_of_mem p hq)
      exact Finset.mem_image.mpr ⟨(p, ps), Finset.mem_product.mpr ⟨hmem, htail⟩, rfl⟩

/-- The actual lower rough modulus enters the original fine box of its
own canonical label list. -/
theorem original_rough_modulus_mem_fine_box {N cap d : ℕ} {w z tau : ℝ}
    (hN : 1 < (N : ℝ)) (htau : 0 < tau) (hd : d ∈ «universe» N cap w z) :
    d.primeFactorsList.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      ((label N tau d).map Int.toNat) := by
  obtain ⟨hsub, _⟩ := canonical_subword_of_universe N cap w z hd
  simpa only [label, List.map_map, Function.comp_def] using
    rough_word_in_fine_box hN htau d.primeFactorsList.reverse (fun p hp => hsub.subset hp)

/-- Factor the actual modulus at the very label partition returned by
the original W allocation. Each group has its original prime fine slots
and the corresponding fixed endpoint product bound. -/
theorem actual_rounded_W_group_products {N cap d : ℕ} {w z tau A B C : ℝ}
    (hN : 1 < (N : ℝ)) (htau : 0 < tau) (hd : d ∈ «universe» N cap w z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat)) :
    let g := roundedWBins N tau A B C d
    let key := fun j => (actualPrimeFineLabelIntegerUpper N tau j : ℝ)
    ∃ left middle right,
      left ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left ∧
      middle ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle ∧
      right ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right ∧
      left.prod * middle.prod * right.prod = d ∧
      (left.prod : ℝ) ≤ wp key g.left ∧ (middle.prod : ℝ) ≤ wp key g.middle ∧
      (right.prod : ℝ) ≤ wp key g.right := by
  have hmem := original_rough_modulus_mem_fine_box hN htau hd
  have hprod := (canonical_subword_of_universe N cap w z hd).2
  simpa only [hprod] using whole_atom_same_bins N tau hperm d.primeFactorsList.reverse hmem

end

end ImbalancedChen.P2OriginalLowerWRoundedGroups
