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

#print axioms physicalOrders_singleton_of_disjoint_labels
end
end ImbalancedChen.F043V4
