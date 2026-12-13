import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
LEAN_MODULE_COMPILE_PASS / GENERIC SUPPLIER ONLY / NOT_ROOT_ACCEPTED.
F096.additive uses the integral of the genuine switched density, not a
pointwise majorant constructed from a cell average.
P i is an original method-zero parent; E is the same paired mask.
The finite parent enclosures and the actual deleted integral lower
bound remain explicit proof obligations, not axioms.
-/
namespace ImbalancedChen.F096AdditiveSwitch

open MeasureTheory Set
open scoped BigOperators

noncomputable def K0 : ℝ := 67619 / 10000
noncomputable def K : ℝ := 8452171 / 1250000
noncomputable def crop0 : ℝ := 2095161 / 1000000000
noncomputable def crop1 : ℝ := 3799514 / 1000000000
noncomputable def extra : ℝ := 558583 / 1000000000
noncomputable def extraLower : ℝ := 55858378943374979 / 100000000000000000000

theorem K_pos : 0 < K := by norm_num [K]
theorem K_le_K0 : K ≤ K0 := by norm_num [K,K0]
theorem K0_pos : 0 < K0 := by norm_num [K0]

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

theorem affine_cell (T A s : ℝ) (hT : K0*T ≤ A) (hs : s ≤ A/K0) :
    K*T ≤ A-(K0-K)*s := by
  have hTa : T ≤ A/K0 := (le_div_iff₀ K0_pos).2 (by nlinarith only [hT])
  have hscale := mul_le_mul_of_nonneg_left hTa K_pos.le
  have hsl := mul_nonneg (sub_nonneg.mpr K_le_K0) (sub_nonneg.mpr hs)
  have hcancel : K0*(A/K0)=A := by field_simp [ne_of_gt K0_pos]
  nlinarith only [hscale,hsl,hcancel]

/-- Direct retained-domain switched coefficient in Chen-quarter units.
Both crop payments and the new gross are charged once. No bound on
the actual removed arithmetic count is used. -/
theorem retained_switch_budget (S : Finset ι) (P : ι → Set X)
    (E : Set X) (T : X → ℝ) (A slope : ι → ℝ)
    (hP : ∀ i ∈ S, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hT : ∀ i ∈ S, IntegrableOn T (P i) μ)
    (hfull : ∀ i ∈ S, K*(∫ x in P i, T x ∂μ) ≤ A i-(K0-K)*slope i)
    (hdeleted : crop0+crop1+extraLower ≤
        (∑ i ∈ S, K*(∫ x in P i ∩ E, T x ∂μ))/4) :
    (∑ i ∈ S, K*(∫ x in P i \ E, T x ∂μ))/4 <
        (∑ i ∈ S, (A i-(K0-K)*slope i))/4-crop0-crop1-extra := by
  have hsplit (i : ι) (hi : i ∈ S) :
      (∫ x in P i \ E, T x ∂μ) =
        (∫ x in P i, T x ∂μ) - (∫ x in P i ∩ E, T x ∂μ) := by
    have heq : P i \ E = P i \ (P i ∩ E) := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1,fun h => hx.2 h.2⟩
      · intro hx
        exact ⟨hx.1,fun h => hx.2 ⟨hx.1,h⟩⟩
    rw [heq,setIntegral_sdiff ((hP i hi).inter hE) (hT i hi) inter_subset_left]
  have hsum : (∑ i ∈ S, K*(∫ x in P i \ E, T x ∂μ)) =
      (∑ i ∈ S, K*(∫ x in P i, T x ∂μ)) -
      (∑ i ∈ S, K*(∫ x in P i ∩ E, T x ∂μ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsplit i hi,mul_sub]
  have hupper : (∑ i ∈ S, K*(∫ x in P i, T x ∂μ)) ≤
      ∑ i ∈ S, (A i-(K0-K)*slope i) := Finset.sum_le_sum hfull
  have hmargin : extra < extraLower := by norm_num [extra,extraLower]
  linarith only [hsum,hupper,hdeleted,hmargin]

end ImbalancedChen.F096AdditiveSwitch
