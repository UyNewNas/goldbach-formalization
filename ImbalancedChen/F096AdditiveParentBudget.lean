import ImbalancedChen.F096AdditiveSwitchBudget
import ImbalancedChen.F096AdditiveParentPartition

/-!
V4 F096.additive parentwise wrapper.
A direct lower bound on the deleted integral is converted, using the
actual finite disjoint parent partition, into the sum of the SAME
integrand on each parent intersection. The retained complement is then
bounded parent-by-parent by the generic additive switch budget.
No arithmetic count is subtracted from a whole-domain count.
-/
namespace ImbalancedChen.F096AdditiveParentBudget

open MeasureTheory Set
open scoped BigOperators
open ImbalancedChen.F096AdditiveSwitch

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}

/-- V4 additive budget from a direct deleted-mass lower bound and an
explicit finite disjoint parent partition. The actual historical parent
family, method labels, slope data, and F086 count supplier remain inputs. -/
theorem retained_parent_complement_budget
    (P : ι → Set X) (E : Set X) (T : X → ℝ) (A slope : ι → ℝ)
    (hP : ∀ i, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hdisjoint : Pairwise (fun i j : ι => Disjoint (P i) (P j)))
    (hcover : E ⊆ ⋃ i, P i)
    (hTparent : ∀ i, IntegrableOn T (P i) μ)
    (hTdeleted : IntegrableOn (fun x => K*T x) E μ)
    (hfull : ∀ i, K*(∫ x in P i, T x ∂μ) ≤ A i-(K0-K)*slope i)
    (hdeletedGlobal : crop0+crop1+extraLower ≤
      (∫ x in E, K*T x ∂μ)/4) :
    (∑ i ∈ Finset.univ, K*(∫ x in P i \ E, T x ∂μ))/4 <
      (∑ i ∈ Finset.univ, (A i-(K0-K)*slope i))/4-crop0-crop1-extra := by
  have hpartition :=
    F096AdditiveParentPartition.integral_deleted_eq_parent_intersections
      P E (fun x => K*T x) hP hE hdisjoint hcover hTdeleted
  have hsum : (∫ x in E, K*T x ∂μ) =
      ∑ i : ι, K*(∫ x in P i ∩ E, T x ∂μ) := by
    calc
      _ = ∑ i : ι, ∫ x in P i ∩ E, K*T x ∂μ := hpartition
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul]
  have hdeleted : crop0+crop1+extraLower ≤
      (∑ i ∈ Finset.univ, K*(∫ x in P i ∩ E, T x ∂μ))/4 := by
    rw [hsum] at hdeletedGlobal
    simpa using hdeletedGlobal
  exact retained_switch_budget Finset.univ P E T A slope
    (fun i _ => hP i) hE (fun i _ => hTparent i)
    (fun i _ => hfull i) hdeleted

end ImbalancedChen.F096AdditiveParentBudget
