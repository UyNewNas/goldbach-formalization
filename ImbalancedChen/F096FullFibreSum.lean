import ImbalancedChen.F096FactoredArithmetic
import ImbalancedChen.F096FactoredBinding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
SOURCE_ONLY / NOT_ROOT_ACCEPTED.
F096: transfer the checked strip sums to the literal dependent Row type
and the actual full-fibre iterated integrals. The original E0 labels, not
a reconstructed residual test, select the two groups. This is not yet
the identification with the four-dimensional deleted set integral.
-/
namespace ImbalancedChen.F096FullFibreSum

open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2OriginalQ80PairedLogPayload
open P2HistoricLogPointInterpreter
open scoped BigOperators

set_option maxRecDepth 10000

abbrev DataQ := F096FactoredData.Q

def group (r : Row) : Bool :=
  decide (P1E0E1.e0FirstU r.1 ≤ (indices r).2)

def numerator (g : Bool) (r : Row) : ℕ :=
  if group r == g then F096FactoredData.rowLower r.1 (indices r).2 else 0

noncomputable def rowIntegral (r : Row) : ℝ :=
  F096FullFibre.fullLocalIntegral (PairedV2.K : ℝ) PairedV2.a
    (tLower (indices r).1) (tUpper (indices r).1)
    (uLower (indices r).2) (uUpper (indices r).2)

noncomputable def groupIntegral (g : Bool) : ℝ :=
  ∑ r : Row, if group r == g then rowIntegral r else 0

private theorem sum_range_eq_list (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

/-- No stored group total is assumed: the entire dependent row family
is reindexed onto exactly the finite ranges already checked in Lean. -/
theorem numerator_sum_eq_strips (g : Bool) :
    (∑ r : Row, numerator g r) =
      ∑ i : Fin 186, F096FactoredData.stripSum g i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  let f : ℕ → ℕ := fun k =>
    if (decide (F096FactoredData.e0first i ≤ F096FactoredData.first i+k)) == g
    then F096FactoredData.rowLower i (F096FactoredData.first i+k) else 0
  calc
    (∑ j : Fin (512-firstU i), numerator g ⟨i,j⟩) =
        ∑ j : Fin (512-firstU i), f j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [numerator, group, indices, f,
        F096FactoredBinding.first_identity, F096FactoredBinding.e0_identity] <;> rfl
    _ = ∑ j ∈ Finset.range (512-firstU i), f j := (Finset.sum_range f).symm
    _ = F096FactoredData.stripSum g i := by
      rw [sum_range_eq_list, ← F096FactoredBinding.first_identity i]
      rfl

theorem row_integral_lower (r : Row) :
    (F096FactoredData.rowLower r.1 (indices r).2 : ℝ) / (DataQ : ℝ) ≤
      rowIntegral r := by
  obtain ⟨haZ,hZl,hlu,_,hht,htt,_,_⟩ := row_endpoint_bounds r
  have ht : 0 < tLower (indices r).1 :=
    (by norm_num [PairedV2.h] : 0 < PairedV2.h).trans hht
  have ha : manuscriptA ≤ uLower (indices r).2 := by
    change PairedV2.a ≤ uLower (indices r).2
    exact haZ.le.trans hZl
  have hc := F096FullFibreQ80.fullQ80_contains_integral
    (tLower (indices r).1) (tUpper (indices r).1)
    (uLower (indices r).2) (uUpper (indices r).2) ht htt.le ha hlu.le
  have hl := ((contains_iff _ _).mp hc).1
  rw [← F096FactoredBinding.row_lower_identity r] at hl
  simpa [decode, DataQ, F096FactoredData.Q,
    P2HistoricQ80DefectLookup.Q, rowIntegral, manuscriptK, manuscriptA,
    PairedV2.K, PairedV2.a] using hl

theorem group_integral_lower (g : Bool) :
    ((∑ i : Fin 186, F096FactoredData.stripSum g i : ℕ) : ℝ) /
        (DataQ : ℝ) ≤ groupIntegral g := by
  rw [← numerator_sum_eq_strips g, Nat.cast_sum, Finset.sum_div]
  unfold groupIntegral
  apply Finset.sum_le_sum
  intro r hr
  by_cases hg : group r == g
  · simpa [numerator,hg] using row_integral_lower r
  · simp [numerator,hg]

/-- The two original crop endpoints hold for the actual row integrals,
after the factor checks and analytic adapter have been kernel accepted. -/
theorem E0_integral_strict :
    (2095161/1000000000 : ℝ) < groupIntegral true := by
  apply lt_of_lt_of_le _ (group_integral_lower true)
  apply (div_lt_div_iff₀ (by norm_num) (by norm_num [DataQ,F096FactoredData.Q])).2
  exact_mod_cast F096FactoredData.strict0

theorem E1_integral_strict :
    (3799514/1000000000 : ℝ) < groupIntegral false := by
  apply lt_of_lt_of_le _ (group_integral_lower false)
  apply (div_lt_div_iff₀ (by norm_num) (by norm_num [DataQ,F096FactoredData.Q])).2
  exact_mod_cast F096FactoredData.strict1

theorem group_integral_total :
    groupIntegral true + groupIntegral false = ∑ r : Row, rowIntegral r := by
  unfold groupIntegral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  cases hg : group r <;> simp [hg]

theorem full_iterated_half_baseline_strict :
    (5894675/1000000000 : ℝ) < ∑ r : Row, rowIntegral r := by
  rw [← group_integral_total]
  linarith only [E0_integral_strict,E1_integral_strict]

end ImbalancedChen.F096FullFibreSum
