import ImbalancedChen.P3BActualTaggedConductorBandRemainder

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open P3BSubhalfHighGlobal

theorem highDiscrepancy_zero_sub_eq_low (R N : ℕ) (d : MediumAtom) (q : ℕ)
    (hq : 0 < q) :
    highDiscrepancy 0 N d q - highDiscrepancy R N d q = lowDiscrepancy R N d q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [highDiscrepancy_sub_eq_band 0 R N d q (Nat.zero_le R)]
  unfold lowDiscrepancy
  congr 1
  simp only [nonprincipalCharacters, sum_filter]
  apply sum_congr rfl
  intro chi _
  have hc : 0 < chi.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero chi)
  simp only [hc, true_and]

private theorem highDiscrepancy_eq_zero_of_level_le (R N : ℕ) (d : MediumAtom)
    (q : ℕ) (hq : 0 < q) (h : q ≤ R) :
    highDiscrepancy R N d q = 0 := by
  unfold highDiscrepancy
  have hz : (((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
      (fun chi => R < chi.conductor)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro chi hchi
    exact (not_lt_of_ge ((Nat.le_of_dvd hq (DirichletCharacter.conductor_dvd_level chi)).trans h))
      (mem_filter.mp hchi).2
  rw [hz, sum_empty, zero_div]

theorem modeHighRemainderAbove_eq_max_cutoff
    {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeHighRemainderAbove R D s cap w z tau L keep tag =
      modeHighRemainderAbove R (max D R) s cap w z tau L keep tag := by
  unfold modeHighRemainderAbove
  congr 1
  apply sum_congr rfl
  intro owner _
  dsimp only
  apply sum_congr rfl
  intro key _
  unfold highCellErrorAbove
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  by_cases hD : D < a*q
  · by_cases hR : R < a*q
    · have hmax : max D R < a*q := max_lt hD hR
      simp only [if_pos hD, if_pos hmax]
    · have hmax : ¬ max D R < a*q :=
        fun h => hR (lt_of_le_of_lt (le_max_right D R) h)
      have hz := highDiscrepancy_eq_zero_of_level_le R s.N (s.ownerAtom owner)
        (a*q) (lt_of_le_of_lt (Nat.zero_le D) hD) (le_of_not_gt hR)
      simp only [if_pos hD, if_neg hmax, hz]
  · have hmax : ¬ max D R < a*q :=
      fun h => hD (lt_of_le_of_lt (le_max_left D R) h)
    simp only [if_neg hD, if_neg hmax]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.highDiscrepancy_zero_sub_eq_low
#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.modeHighRemainderAbove_eq_max_cutoff
