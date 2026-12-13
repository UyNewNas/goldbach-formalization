import ImbalancedChen.F043V4ThreeGroup
import ImbalancedChen.F043V4FineWordOneBound

/-! F043.6 / F043.word.rev1: the actual selected-pair group lists
need not be weakly decreasing. Transport the fine-label normalization
along a permutation, then use the actual partition, without modifying
the frozen whole-box assignment or claiming a marked-role factor. -/
namespace ImbalancedChen.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

theorem fineWordCoefficient_perm (N : ℕ) (τ : ℝ)
    (J K : List ℕ) (hp : J.Perm K) (q : ℕ) :
    actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J) q =
      actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) K) q := by
  let B := actualPrimeFineLabelFinset N τ
  have hcount (T : Finset (List ℕ)) :
      (∑ ps ∈ T, (if ps.prod = q then (1:ℝ) else 0)) =
        (actualPrimeTupleCoefficient T q : ℝ) := by
    rw [← Finset.sum_filter]
    simp [actualPrimeTupleCoefficient]
  have h := actualPrimeSlotBox_product_sum_perm B hp
    (fun b => if b=q then (1:ℝ) else 0)
  rw [hcount,hcount] at h
  exact_mod_cast h

theorem fineWordMultiplicity_perm (J K : List ℕ) (hp : J.Perm K) :
    actualPrimeFineWordMultiplicity J = actualPrimeFineWordMultiplicity K := by
  have hs : J.toFinset = K.toFinset := by
    ext i
    simp only [List.mem_toFinset]
    exact hp.mem_iff
  unfold actualPrimeFineWordMultiplicity
  rw [hs]
  apply Finset.prod_congr rfl
  intro i _
  rw [hp.count_eq i]

theorem groupGamma_mem_Icc_allOrders (N : ℕ) (τ : ℝ)
    (hN : 1≤N) (hτ : 0≤τ) (J : List ℕ) (q : ℕ) :
    groupGamma N τ J q ∈ Set.Icc (0:ℝ) 1 := by
  let K := J.mergeSort (· ≥ ·)
  have hp : J.Perm K := (List.mergeSort_perm J _).symm
  have hs : K.Pairwise (· ≥ ·) := List.sortedGE_mergeSort.pairwise
  unfold groupGamma
  rw [fineWordCoefficient_perm N τ J K hp q,fineWordMultiplicity_perm J K hp]
  exact fineWordGamma_mem_Icc N τ hN hτ K hs q

/-- The exact physical selected-pair lists, with their original
whole-box permutation and V4 fine-label factors. This is unrestricted
whole-box regrouping only; marked order weights remain separate. -/
theorem actualSelectedPair_fineTensor (N : ℕ) (τ : ℝ)
    (D A : ℝ) (yz : Bool) (upper : ℕ→ℕ)
    (p : Fin 3→ℕ) (tail : List ℕ) (c : ℝ) (H : ℕ→ℝ) :
    let J := p 0 :: p 1 :: p 2 :: tail
    let slots := actualFrozenSelectedPairSlots D A yz upper p tail
    let J₁ := slots.1
    let J₂ := slots.2.1
    let J₃ := slots.2.2
    (∑ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J,
      (c/(actualPrimeFineWordMultiplicity J:ℝ))*H ps.prod) =
      ∑ a ∈ groupCarrier N τ J₁, ∑ b ∈ groupCarrier N τ J₂,
        ∑ d ∈ groupCarrier N τ J₃,
          (c*((actualPrimeFineWordMultiplicity J₁:ℝ)*
              (actualPrimeFineWordMultiplicity J₂:ℝ)*
              (actualPrimeFineWordMultiplicity J₃:ℝ))/
              (actualPrimeFineWordMultiplicity J:ℝ)) *
          groupGamma N τ J₁ a * groupGamma N τ J₂ b *
          groupGamma N τ J₃ d * H (a*b*d) := by
  dsimp only
  exact actualThreeGroup_normalized N τ _ _ _ _
    (actualFrozenSelectedPairSlots_perm D A yz upper p tail).symm c H

#print axioms fineWordCoefficient_perm
#print axioms fineWordMultiplicity_perm
#print axioms groupGamma_mem_Icc_allOrders
#print axioms actualSelectedPair_fineTensor
end
end ImbalancedChen.F043V4
