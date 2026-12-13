import ImbalancedChen.F096AdditiveIntegralAccounting
import ImbalancedChen.F096AdditiveParentPartition
import Mathlib.Tactic.Linarith

/-!
F096.additive: the actual parentwise restriction contract.
For each selected original parent, the F086 switched estimate is applied
on the retained complement itself. The subtracted term is the same
integrand on that parent's deleted intersection. No whole-domain count
upper bound is subtracted and no cell average is converted to a pointwise
bound.
-/
namespace ImbalancedChen.F096AdditiveParentwise

open MeasureTheory Set
open scoped BigOperators

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}

theorem parent_restricted_count_bound
    (P : ι → Set X) (E : Set X) (T : X → ℝ)
    (C A slope : ι → ℝ) (K K0 : ℝ)
    (hP : ∀ i, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hT : ∀ i, IntegrableOn T (P i) μ)
    (hcount : ∀ i, C i ≤ K * (∫ x in P i \ E, T x ∂μ))
    (hfull : ∀ i, K * (∫ x in P i, T x ∂μ) ≤
      A i - (K0-K)*slope i) :
    ∀ i, C i ≤ A i - (K0-K)*slope i -
      K * (∫ x in P i ∩ E, T x ∂μ) := by
  intro i
  have hsplit := ImbalancedChen.F096Additive.retained_integral_eq
    (P i) E T (hP i) hE (hT i)
  calc
    C i ≤ K * (∫ x in P i \ E, T x ∂μ) := hcount i
    _ = K * (∫ x in P i, T x ∂μ) -
        K * (∫ x in P i ∩ E, T x ∂μ) := by rw [hsplit]; ring
    _ ≤ A i - (K0-K)*slope i -
        K * (∫ x in P i ∩ E, T x ∂μ) := by linarith [hfull i]

theorem sum_parent_restricted_count_bound
    (P : ι → Set X) (E : Set X) (T : X → ℝ)
    (C A slope : ι → ℝ) (K K0 : ℝ)
    (hP : ∀ i, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hT : ∀ i, IntegrableOn T (P i) μ)
    (hdisjoint : Pairwise (fun i j : ι => Disjoint (P i) (P j)))
    (hcover : E ⊆ ⋃ i, P i)
    (hTint : IntegrableOn T E μ)
    (hcount : ∀ i, C i ≤ K * (∫ x in P i \ E, T x ∂μ))
    (hfull : ∀ i, K * (∫ x in P i, T x ∂μ) ≤
      A i - (K0-K)*slope i) :
    (∑ i, C i) ≤
      (∑ i, (A i - (K0-K)*slope i)) - K * (∫ x in E, T x ∂μ) := by
  have hparent := parent_restricted_count_bound
    P E T C A slope K K0 hP hE hT hcount hfull
  have hpartition := ImbalancedChen.F096AdditiveParentPartition.integral_deleted_eq_parent_intersections
    P E T hP hE hdisjoint hcover hTint
  calc
    (∑ i, C i) ≤ ∑ i, (A i - (K0-K)*slope i -
        K * (∫ x in P i ∩ E, T x ∂μ)) :=
      Finset.sum_le_sum (fun i _ => hparent i)
    _ = (∑ i, (A i - (K0-K)*slope i)) -
        K * (∑ i, ∫ x in P i ∩ E, T x ∂μ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i, (A i - (K0-K)*slope i)) -
        K * (∫ x in E, T x ∂μ) := by rw [← hpartition]

end ImbalancedChen.F096AdditiveParentwise
