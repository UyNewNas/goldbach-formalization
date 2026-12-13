import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-! F043.6: sharpen total-slot factorial to the repeated-label factorial
product on the actual disjoint fine alphabet. Includes repeated primes
and off-support integers, without removing the squarefree collision error.
This candidate must be compiled before use. -/
namespace ImbalancedChen.F043V4
noncomputable section
open scoped Classical BigOperators

theorem blockCoefficient_le_labelFactorial (N : ℕ) (τ : ℝ) (hN : 1 ≤ N)
    (hτ : 0 ≤ τ) (blocks : List (ℕ × ℕ))
    (hlabels : blocks.Pairwise (fun a b => a.1 ≠ b.1)) (n : ℕ) :
    actualPrimeTupleCoefficient
      (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ)
        (actualPrimeLabelBlocksWord blocks)) n ≤
      actualPrimeLabelBlocksFactorial blocks := by
  induction blocks generalizing n with
  | nil =>
      change (({[]} : Finset (List ℕ)).filter (fun ps => ps.prod = n)).card ≤ 1
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  | cons a blocks ih =>
      rcases a with ⟨i, m⟩
      obtain ⟨hcross, htail⟩ := List.pairwise_cons.mp hlabels
      let B := actualPrimeFineLabelFinset N τ
      let L := List.replicate m i
      let R := actualPrimeLabelBlocksWord blocks
      let T := actualPrimeSlotBox B L
      let U := actualPrimeSlotBox B R
      let S := (actualPrimeSlotBox B (L ++ R)).filter (fun ps => ps.prod = n)
      change S.card ≤ m.factorial * actualPrimeLabelBlocksFactorial blocks
      by_cases hne : S.Nonempty
      · obtain ⟨ps, hps⟩ := hne
        obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hps
        obtain ⟨as, has, bs, hbs, rfl⟩ :=
          (actualPrimeSlotBox_mem_append B L R ps).mp hbox
        have hTprime : ∀ ps ∈ T, ∀ p ∈ ps, Nat.Prime p :=
          actualPrimeSlotBox_prime B L
            (fun _ _ p hp => (mem_actualPrimeFineLabelFinset.mp hp).1)
        have hUprime : ∀ ps ∈ U, ∀ p ∈ ps, Nat.Prime p :=
          actualPrimeSlotBox_prime B R
            (fun _ _ p hp => (mem_actualPrimeFineLabelFinset.mp hp).1)
        have hTin : ∀ ps ∈ T, ∀ p ∈ ps, p ∈ B i := by
          intro qs hqs p hp
          exact actualPrimeSlotBox_forall B L (fun p => p ∈ B i)
            (by
              intro j hj p hp
              have heq := (List.mem_replicate.mp hj).2
              simpa [heq] using hp) qs hqs p hp
        have hUout : ∀ ps ∈ U, ∀ p ∈ ps, p ∉ B i := by
          apply actualPrimeSlotBox_forall B R
          intro j hj p hp hpi
          obtain ⟨b, hb, rfl⟩ := actualPrimeLabelBlocksWord_mem hj
          exact Finset.disjoint_left.mp
            (actualPrimeFineLabelFinset_disjoint hN hτ (hcross b hb)) hpi hp
        let T' := T.filter (fun qs => qs.prod = as.prod)
        let U' := U.filter (fun qs => qs.prod = bs.prod)
        have hsubset : S ⊆ (T'.product U').image (fun p => p.1 ++ p.2) := by
          intro qs hqs
          obtain ⟨hqbox, hqprod⟩ := Finset.mem_filter.mp hqs
          obtain ⟨cs, hcs, ds, hds, rfl⟩ :=
            (actualPrimeSlotBox_mem_append B L R qs).mp hqbox
          have hprodEq : cs.prod * ds.prod = as.prod * bs.prod := by
            simpa only [List.prod_append] using hqprod.trans hprod.symm
          have hsplit := actualPrimeVector_split_product_eq (B i) cs ds as bs
            (fun p hp => (List.mem_append.mp hp).elim
              (hTprime cs hcs p) (hUprime ds hds p))
            (fun p hp => (List.mem_append.mp hp).elim
              (hTprime as has p) (hUprime bs hbs p))
            (hTin cs hcs) (hUout ds hds) (hTin as has) (hUout bs hbs) hprodEq
          exact Finset.mem_image.mpr ⟨(cs, ds), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hcs, hsplit.1⟩,
              Finset.mem_filter.mpr ⟨hds, hsplit.2⟩⟩, rfl⟩
        have hT : T'.card ≤ m.factorial := by
          apply actualPrimeTupleCoefficient_le_factorial T m as.prod
          · intro qs hqs
            simpa [L] using actualPrimeSlotBox_length B L qs hqs
          · exact hTprime
        have hU : U'.card ≤ actualPrimeLabelBlocksFactorial blocks :=
          ih htail bs.prod
        calc
          S.card ≤ ((T'.product U').image (fun p => p.1 ++ p.2)).card :=
            Finset.card_le_card hsubset
          _ ≤ (T'.product U').card := Finset.card_image_le
          _ = T'.card * U'.card := Finset.card_product _ _
          _ ≤ _ := Nat.mul_le_mul hT hU
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _

theorem fineWordCoefficient_le_labelFactorial (N : ℕ) (τ : ℝ)
    (hN : 1 ≤ N) (hτ : 0 ≤ τ) (J : List ℕ)
    (hJ : J.Pairwise (· ≥ ·)) (n : ℕ) :
    actualPrimeTupleCoefficient (actualPrimeSlotBox
      (actualPrimeFineLabelFinset N τ) J) n ≤ actualPrimeFineWordMultiplicity J := by
  have h := blockCoefficient_le_labelFactorial N τ hN hτ
    (actualPrimeFineLabelBlocksOfWord J)
    ((actualPrimeFineLabelBlocksOfWord_order J hJ).imp (fun h => Nat.ne_of_gt h)) n
  simpa only [actualPrimeFineLabelBlocksOfWord_word,
    actualPrimeFineLabelBlocksOfWord_factorial J hJ] using h

theorem fineWordGamma_mem_Icc (N : ℕ) (τ : ℝ)
    (hN : 1 ≤ N) (hτ : 0 ≤ τ) (J : List ℕ)
    (hJ : J.Pairwise (· ≥ ·)) (n : ℕ) :
    (actualPrimeTupleCoefficient (actualPrimeSlotBox
      (actualPrimeFineLabelFinset N τ) J) n : ℝ) /
        (actualPrimeFineWordMultiplicity J : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < actualPrimeFineWordMultiplicity J := by
    unfold actualPrimeFineWordMultiplicity
    exact Finset.prod_pos fun i _ => Nat.factorial_pos _
  have hposR : (0 : ℝ) < actualPrimeFineWordMultiplicity J := by
    exact_mod_cast hpos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hposR.le, (div_le_one hposR).mpr ?_⟩
  exact_mod_cast fineWordCoefficient_le_labelFactorial N τ hN hτ J hJ n

#print axioms blockCoefficient_le_labelFactorial
#print axioms fineWordCoefficient_le_labelFactorial
#print axioms fineWordGamma_mem_Icc
end
end ImbalancedChen.F043V4
