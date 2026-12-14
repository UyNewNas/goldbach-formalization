import ImbalancedChen.F043V4PhysicalRoles

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, pending tagged Strict replay.
The original half-open fine-label intervals are strictly separated.
Thus a physical prime already assigned to one original label cannot be
permuted into another label. The precedence condition is discharged from
the original label order, not imposed as a free marked-factor premise.
-/

namespace ImbalancedChen.F043V4
noncomputable section
open scoped Classical BigOperators

/-- Coordinatewise source binding for the original Cartesian slot box.
This is the literal list coordinate, not merely membership in the union
of all label sets. -/
theorem actualPrimeSlotBox_getElem_mem
    {ι : Type*} (B : ι → Finset ℕ) (input : List ι)
    {ps : List ℕ} (hps : ps ∈ actualPrimeSlotBox B input)
    (i : ℕ) (hi : i < ps.length) :
    ps[i] ∈ B (input[i]'(by
      have hlen := actualPrimeSlotBox_length B input ps hps
      omega)) := by
  induction input generalizing ps i with
  | nil =>
      have hnil : ps = [] := by simpa [actualPrimeSlotBox] using hps
      subst ps
      simp at hi
  | cons a input ih =>
      obtain ⟨⟨p, ps'⟩, hmem, rfl⟩ := Finset.mem_image.mp hps
      obtain ⟨hp, hps'⟩ := Finset.mem_product.mp hmem
      by_cases hzero : i = 0
      · subst i
        simpa using hp
      · have hi' : i < ps'.length + 1 := by simpa using hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by omega
        have hj : j < ps'.length := by omega
        have htail := ih hps' j hj
        simpa using htail

/-- The original slot-box label at each physical tuple position. -/
def actualPrimeSlotBoxLabel {ι : Type*} (B : ι → Finset ℕ)
    (input : List ι) {ps : List ℕ}
    (hps : ps ∈ actualPrimeSlotBox B input) (i : Fin ps.length) : ι :=
  input[i.val]'(by
    have hlen := actualPrimeSlotBox_length B input ps hps
    omega)

/-- On a physical prime list, disjoint original fine-label intervals force
every admissible role permutation to be the identity. hbase is the literal
source binding: the prime at each original occurrence belongs to that
occurrence's actual half-open fine-label interval. horder records the
original strict label order for the frozen precedence relation. -/
theorem physicalOrders_singleton_of_disjoint_labels
    {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (ps : List ℕ) (label : Fin ps.length → ℕ)
    (precedes : Fin ps.length → Fin ps.length → Prop)
    (hbase : ∀ i, ps.get i ∈ actualPrimeFineLabelFinset N τ (label i))
    (hinj : Function.Injective label)
    (horder : ∀ i j, precedes i j → label j < label i) :
    physicalOrders N τ ps label precedes = {Equiv.refl (Fin ps.length)} := by
  ext σ
  constructor
  · intro hσ
    apply Finset.mem_singleton.mpr
    apply Equiv.ext
    intro i
    by_contra hne
    have hlabels : label i ≠ label (σ i) := by
      intro heq
      exact hne (hinj heq).symm
    have hσmem : ps.get (σ i) ∈ actualPrimeFineLabelFinset N τ (label i) := by
      simpa [physicalAssignment] using (Finset.mem_filter.mp hσ).2.1 i
    have hbase' : ps.get (σ i) ∈ actualPrimeFineLabelFinset N τ (label (σ i)) :=
      hbase (σ i)
    rcases lt_or_gt_of_ne hlabels with hlt | hgt
    · have hsep := actualPrimeFineLabelFinset_prime_lt hN hτ hlt hbase' hσmem
      exact (Nat.lt_irrefl _) hsep
    · have hsep := actualPrimeFineLabelFinset_prime_lt hN hτ hgt hσmem hbase'
      exact (Nat.lt_irrefl _) hsep
  · intro hσ
    rw [Finset.mem_singleton.mp hσ]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · intro i
      simpa [physicalAssignment] using hbase i
    · intro i j hij
      exact actualPrimeFineLabelFinset_prime_lt hN hτ (horder i j hij)
        (hbase i) (hbase j)

/-- The identity-order result with its source membership discharged from
the actual Cartesian slot box. Distinct original labels and their order
are the only remaining caller facts. -/
theorem physicalOrders_singleton_of_slotBox
    {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (input : List ℕ) {ps : List ℕ}
    (hps : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
    (hinput : Function.Injective input.get)
    (precedes : Fin ps.length → Fin ps.length → Prop)
    (horder : ∀ i j, precedes i j →
      actualPrimeSlotBoxLabel (actualPrimeFineLabelFinset N τ) input hps j <
        actualPrimeSlotBoxLabel (actualPrimeFineLabelFinset N τ) input hps i) :
    physicalOrders N τ ps
      (actualPrimeSlotBoxLabel (actualPrimeFineLabelFinset N τ) input hps) precedes =
        {Equiv.refl (Fin ps.length)} := by
  let label := actualPrimeSlotBoxLabel (actualPrimeFineLabelFinset N τ) input hps
  have hbase : ∀ i, ps.get i ∈ actualPrimeFineLabelFinset N τ (label i) := by
    intro i
    have hmem := actualPrimeSlotBox_getElem_mem
      (actualPrimeFineLabelFinset N τ) input hps i.val i.isLt
    simpa [label, actualPrimeSlotBoxLabel] using hmem
  have hlen : ps.length = input.length :=
    actualPrimeSlotBox_length (actualPrimeFineLabelFinset N τ) input ps hps
  have hinj : Function.Injective label := by
    intro i j hij
    apply Fin.ext
    have hEq : input.get ⟨i.val, by omega⟩ = input.get ⟨j.val, by omega⟩ := by
      simpa [label, actualPrimeSlotBoxLabel] using hij
    exact congrArg Fin.val (hinput hEq)
  exact physicalOrders_singleton_of_disjoint_labels hN hτ ps label precedes
    hbase hinj horder

#print axioms actualPrimeSlotBox_getElem_mem
#print axioms physicalOrders_singleton_of_disjoint_labels
#print axioms physicalOrders_singleton_of_slotBox
end
end ImbalancedChen.F043V4
