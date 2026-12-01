import ImbalancedChen.P4AUpperTaggedParityCompiler
import ImbalancedChen.P2LowerCanonicalRetainedTrace
import ImbalancedChen.FirstExitValidSelection

/-!
The actual raw support and opposite tagged witnesses are identified with
canonical first-exit selections, before any affine-wall or mass estimate.
-/
namespace ImbalancedChen.P4AUpperTaggedMixedWallPayment
noncomputable section
open scoped Classical BigOperators
open P4AUpperTaggedParityCompiler

/-- The complete retained-support test is the actual canonical first-exit
selection. Canonicalization uses the real descending rough-prime carrier. -/
theorem raw_support_iff_canonical_validSelection
    (keep : List ℕ → Bool) (N cap : ℕ) (w z : ℝ) (d : ℕ) :
    d ∈ rawSupport keep N cap w z ↔
      d ∈ «universe» N cap w z ∧
        FirstExitValidSelection (oddFirstExitPolicy keep) [] true
          d.primeFactorsList.reverse := by
  have hmem : d ∈ rawSupport keep N cap w z ↔
      ∃ chosen : List ℕ, List.Sublist chosen (roughPrimeUniverse N cap w z) ∧
        FirstExitValidSelection (oddFirstExitPolicy keep) [] true chosen ∧
          chosen.prod = d := by
    change d ∈ firstExitRetainedModuli (oddFirstExitPolicy keep)
      (roughPrimeUniverse N cap w z) ↔ _
    exact mem_firstExitRetainedModuli_iff_validSelection _ _ _
  constructor
  · intro hd
    obtain ⟨chosen, hsub, hvalid, hprod⟩ := hmem.mp hd
    have heq := P2LowerCanonicalRetainedTrace.actual_chosen_eq_canonical
      N cap w z chosen hsub hprod
    exact ⟨rawSupport_subset_universe keep N cap w z hd, heq ▸ hvalid⟩
  · rintro ⟨hd, hvalid⟩
    obtain ⟨hsub, hprod⟩ :=
      P2LowerCanonicalRetainedTrace.canonical_subword_of_universe N cap w z hd
    exact hmem.mpr ⟨d.primeFactorsList.reverse, hsub, hvalid, hprod⟩

/-- The point being charged, d itself, has an opposite canonical selection
in its own frozen tagged cell. A wall around a different retained witness
alone would not justify a bound for the mass summed at d. -/
theorem crossing_at_point_has_opposite_canonical_selection
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w z tau : ℝ) {d : ℕ}
    (hd : d ∈ «universe» N cap w z) (hc : crossing keep tag N cap w z tau d) :
    ∃ e ∈ cell tag N cap w z tau d, tag e = tag d ∧
      primeWordLabel N tau e = primeWordLabel N tau d ∧
      ¬(FirstExitValidSelection (oddFirstExitPolicy keep) [] true
          d.primeFactorsList.reverse ↔
        FirstExitValidSelection (oddFirstExitPolicy keep) [] true
          e.primeFactorsList.reverse) := by
  obtain ⟨a, ha, b, hb, hretain, hreject⟩ :=
    crossing_has_opposite_witnesses keep tag N cap w z tau hc
  by_cases hraw : d ∈ rawSupport keep N cap w z
  · refine ⟨b, hb, cell_frozen_tag tag N cap w z tau hb,
      cell_prime_labels tag N cap w z tau hb, ?_⟩
    intro heq
    apply hreject
    exact (raw_support_iff_canonical_validSelection keep N cap w z b).mpr
      ⟨(Finset.mem_filter.mp hb).1,
        heq.mp ((raw_support_iff_canonical_validSelection keep N cap w z d).mp hraw).2⟩
  · refine ⟨a, ha, cell_frozen_tag tag N cap w z tau ha,
      cell_prime_labels tag N cap w z tau ha, ?_⟩
    intro heq
    apply hraw
    exact (raw_support_iff_canonical_validSelection keep N cap w z d).mpr
      ⟨hd, heq.mpr
        ((raw_support_iff_canonical_validSelection keep N cap w z a).mp hretain).2⟩

end
end ImbalancedChen.P4AUpperTaggedMixedWallPayment
