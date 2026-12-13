import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
F096.additive: partition bridge only.
If the actual parent cells are pairwise disjoint and cover the deleted mask,
then the SAME integrand on the deleted mask is exactly the sum of its
integrals over parent intersections. This lemma does not assert that the
historical parent witness satisfies those hypotheses.
-/
namespace ImbalancedChen.F096AdditiveParentPartition

open MeasureTheory Set

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}

/-- Decompose the deleted integral into the same integrand on the actual
parent intersections. Parent coverage and unique ownership are explicit. -/
theorem integral_deleted_eq_parent_intersections
    (P : ι → Set X) (E : Set X) (T : X → ℝ)
    (hP : ∀ i, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hdisjoint : Pairwise (fun i j : ι => Disjoint (P i) (P j)))
    (hcover : E ⊆ ⋃ i, P i)
    (hT : IntegrableOn T E μ) :
    (∫ x in E, T x ∂μ) =
      ∑ i, ∫ x in P i ∩ E, T x ∂μ := by
  have hQmeas : ∀ i, MeasurableSet (P i ∩ E) :=
    fun i => (hP i).inter hE
  have hQdisjoint : Pairwise (fun i j : ι =>
      Disjoint (P i ∩ E) (P j ∩ E)) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hQcover : E = ⋃ i, P i ∩ E := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
      exact Set.mem_iUnion.mpr ⟨i, ⟨hi, hx⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.2
  have hQint : ∀ i, IntegrableOn T (P i ∩ E) μ :=
    fun i => hT.mono_set (fun _ hx => hx.2)
  calc
    (∫ x in E, T x ∂μ) = ∫ x in ⋃ i, P i ∩ E, T x ∂μ :=
      congrArg (fun S : Set X => ∫ x in S, T x ∂μ) hQcover
    _ = ∑ i, ∫ x in P i ∩ E, T x ∂μ :=
      integral_iUnion_fintype hQmeas hQdisjoint hQint

end ImbalancedChen.F096AdditiveParentPartition
