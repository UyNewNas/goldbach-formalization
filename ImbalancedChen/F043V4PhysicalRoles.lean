import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-! F043.6.roles: actual prime assignments on a sorted physical fibre.
No extra axiom or supplied fibre-cardinality premise. The role label
and precedence relation still have to be supplied by each frozen marked
query; this module is the finite arithmetic bridge, not that query audit. -/
namespace ImbalancedChen.F043V4
noncomputable section
open scoped Classical BigOperators

def physicalAssignment (ps : List ℕ) (σ : Equiv.Perm (Fin ps.length)) :
    Fin ps.length → ℕ := fun i => ps.get (σ i)

def physicalOrders (N : ℕ) (τ : ℝ) (ps : List ℕ)
    (label : Fin ps.length → ℕ) (precedes : Fin ps.length → Fin ps.length → Prop) :
    Finset (Equiv.Perm (Fin ps.length)) :=
  Finset.univ.filter fun σ =>
    (∀ i, physicalAssignment ps σ i ∈ actualPrimeFineLabelFinset N τ (label i)) ∧
    (∀ i j, precedes i j → physicalAssignment ps σ j < physicalAssignment ps σ i)

def physicalAssignments (N : ℕ) (τ : ℝ) (ps : List ℕ)
    (label : Fin ps.length → ℕ) (precedes : Fin ps.length → Fin ps.length → Prop) :
    Finset (Fin ps.length → ℕ) :=
  (physicalOrders N τ ps label precedes).image (physicalAssignment ps)

theorem physicalAssignment_injective (ps : List ℕ) (hs : ps.SortedGT) :
    Function.Injective (physicalAssignment ps) := by
  intro σ π he
  apply Equiv.ext
  intro i
  exact hs.nodup.get_inj_iff.mp (congrFun he i)

theorem physicalAssignments_exact (N : ℕ) (τ : ℝ) (ps : List ℕ)
    (hs : ps.SortedGT) (label : Fin ps.length → ℕ)
    (precedes : Fin ps.length → Fin ps.length → Prop)
    (a : Fin ps.length → ℕ) :
    a ∈ physicalAssignments N τ ps label precedes ↔
      Function.Injective a ∧ (∀ i, a i ∈ ps) ∧
      (∀ i, a i ∈ actualPrimeFineLabelFinset N τ (label i)) ∧
      (∀ i j, precedes i j → a j < a i) := by
  constructor
  · intro ha
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
    have hσ' := (Finset.mem_filter.mp hσ).2
    exact ⟨fun i j h => σ.injective (hs.nodup.get_inj_iff.mp h),
      fun i => ps.get_mem (σ i), hσ'.1, hσ'.2⟩
  · rintro ⟨hinj, hmem, hlabel, horder⟩
    let f : Fin ps.length → Fin ps.length :=
      fun i => Classical.choose (List.mem_iff_get.mp (hmem i))
    have hf (i : Fin ps.length) : ps.get (f i) = a i :=
      Classical.choose_spec (List.mem_iff_get.mp (hmem i))
    have hfi : Function.Injective f := by
      intro i j hij
      apply hinj
      rw [← hf i, ← hf j, hij]
    let σ : Equiv.Perm (Fin ps.length) :=
      Equiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩
    have ha : physicalAssignment ps σ = a := funext hf
    apply Finset.mem_image.mpr
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
    rw [ha]
    exact ⟨hlabel, horder⟩

theorem physicalAssignments_card (N : ℕ) (τ : ℝ) (ps : List ℕ)
    (hs : ps.SortedGT) (label : Fin ps.length → ℕ)
    (precedes : Fin ps.length → Fin ps.length → Prop) :
    (physicalAssignments N τ ps label precedes).card =
      (physicalOrders N τ ps label precedes).card :=
  Finset.card_image_of_injective _ (physicalAssignment_injective ps hs)

theorem physicalAssignments_sum (N : ℕ) (τ : ℝ) (ps : List ℕ)
    (hs : ps.SortedGT) (label : Fin ps.length → ℕ)
    (precedes : Fin ps.length → Fin ps.length → Prop)
    (W : (Fin ps.length → ℕ) → ℝ) :
    (∑ a ∈ physicalAssignments N τ ps label precedes, W a) =
      ∑ σ ∈ physicalOrders N τ ps label precedes, W (physicalAssignment ps σ) := by
  exact Finset.sum_image (physicalAssignment_injective ps hs).injOn

/-- On the actual squarefree full product, the unrestricted coefficient
divided by the full word multiplicity is one, before role weights enter.
No full-product Mobius sign is substituted for the residual sign. -/
theorem physicalFullWord_fibre {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (input ps : List ℕ) (hword : input.Pairwise (· ≥ ·))
    (hps : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
    (hs : ps.SortedGT) :
    (actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
      ps.prod : ℝ) = (actualPrimeFineWordMultiplicity input : ℝ) := by
  have hp := actualPrimeSlotBox_prime (actualPrimeFineLabelFinset N τ) input
    (fun _ _ p hp => (mem_actualPrimeFineLabelFinset.mp hp).1) ps hps
  have hsf := actualPrimeVector_squarefree ps hp hs.nodup
  have hmem : ps.prod ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input).filter
      List.SortedGT).image List.prod :=
    Finset.mem_image.mpr ⟨ps, Finset.mem_filter.mpr ⟨hps, hs⟩, rfl⟩
  simpa only [if_pos hsf, if_pos hmem, mul_one] using
    actualPrimeFineWord_literal_multiplicity hN hτ input hword ps.prod

theorem physicalFullWord_role_sum {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (input ps : List ℕ) (hword : input.Pairwise (· ≥ ·))
    (hps : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
    (hs : ps.SortedGT) (label : Fin ps.length → ℕ)
    (precedes : Fin ps.length → Fin ps.length → Prop)
    (W : (Fin ps.length → ℕ) → ℝ) :
    (actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
      ps.prod : ℝ) / (actualPrimeFineWordMultiplicity input : ℝ) *
      (∑ σ ∈ physicalOrders N τ ps label precedes, W (physicalAssignment ps σ)) =
      ∑ a ∈ physicalAssignments N τ ps label precedes, W a := by
  have hm : (actualPrimeFineWordMultiplicity input : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < actualPrimeFineWordMultiplicity input by
      unfold actualPrimeFineWordMultiplicity
      exact Finset.prod_pos fun i _ => Nat.factorial_pos _))
  rw [physicalFullWord_fibre hN hτ input ps hword hps hs, div_self hm, one_mul,
    physicalAssignments_sum N τ ps hs label precedes W]

#print axioms physicalAssignment_injective
#print axioms physicalAssignments_exact
#print axioms physicalAssignments_card
#print axioms physicalAssignments_sum
#print axioms physicalFullWord_fibre
#print axioms physicalFullWord_role_sum
end
end ImbalancedChen.F043V4
