import ImbalancedChen.F096AdditiveSwitchBudget
import ImbalancedChen.F096AdditiveIntegralAccounting
import Mathlib.Tactic.Linarith

/-!
F096.additive: direct retained-domain count bridge.

The F086 premise below is deliberately a count estimate on each actual
parent complement P i \ E. It is NOT obtained by subtracting a deleted
count upper bound from a whole-parent count upper bound.

The same positive integrand T is used on P i, P i ∩ E, and P i \ E.
The per-parent K0 majorant and slope are converted to the K majorant by
F096AdditiveSwitch.affine_cell. The remaining arithmetic F086 supplier
must instantiate hComplementCount for the original, non-priority,
method-zero parent cells.
-/

namespace ImbalancedChen.F096AdditiveCountBridge

open MeasureTheory Set
open scoped BigOperators

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Direct additive transfer. hComplementCount is the actual F086
re-application on each retained complement; no whole-count subtraction
appears in the hypotheses. -/
theorem retained_count_budget
    (S : Finset ι) (P : ι → Set X) (E : Set X)
    (T : X → ℝ) (count A slope : ι → ℝ)
    (hP : ∀ i ∈ S, MeasurableSet (P i))
    (hE : MeasurableSet E)
    (hT : ∀ i ∈ S, IntegrableOn T (P i) μ)
    (hbase : ∀ i ∈ S,
      ImbalancedChen.F096AdditiveSwitch.K0 *
        (∫ x in P i, T x ∂μ) ≤ A i)
    (hslopeNonneg : ∀ i ∈ S, 0 ≤ slope i)
    (hslope : ∀ i ∈ S,
      slope i ≤ A i / ImbalancedChen.F096AdditiveSwitch.K0)
    (hComplementCount : ∀ i ∈ S,
      count i ≤ ImbalancedChen.F096AdditiveSwitch.K *
        (∫ x in P i \ E, T x ∂μ))
    (hdeleted :
      (ImbalancedChen.F096AdditiveSwitch.crop0 +
        ImbalancedChen.F096AdditiveSwitch.crop1 +
        ImbalancedChen.F096AdditiveSwitch.extraLower) ≤
        (∑ i ∈ S,
          ImbalancedChen.F096AdditiveSwitch.K *
            (∫ x in P i ∩ E, T x ∂μ)) / 4) :
    (∑ i ∈ S, count i) / 4 <
      (∑ i ∈ S,
        (A i -
          (ImbalancedChen.F096AdditiveSwitch.K0 -
            ImbalancedChen.F096AdditiveSwitch.K) * slope i)) / 4 -
        ImbalancedChen.F096AdditiveSwitch.crop0 -
        ImbalancedChen.F096AdditiveSwitch.crop1 -
        ImbalancedChen.F096AdditiveSwitch.extra := by
  have hfull : ∀ i ∈ S,
      ImbalancedChen.F096AdditiveSwitch.K *
        (∫ x in P i, T x ∂μ) ≤
          A i -
            (ImbalancedChen.F096AdditiveSwitch.K0 -
              ImbalancedChen.F096AdditiveSwitch.K) * slope i := by
    intro i hi
    exact ImbalancedChen.F096AdditiveSwitch.affine_cell
      (∫ x in P i, T x ∂μ) (A i) (slope i)
      (hbase i hi) (hslope i hi)

  have hsplit (i : ι) (hi : i ∈ S) :
      (∫ x in P i \ E, T x ∂μ) =
        (∫ x in P i, T x ∂μ) -
          (∫ x in P i ∩ E, T x ∂μ) := by
    exact ImbalancedChen.F096Additive.retained_integral_eq (μ := μ)
      (P i) E T (hP i hi) hE (hT i hi)

  have hsum :
      (∑ i ∈ S,
        ImbalancedChen.F096AdditiveSwitch.K *
          (∫ x in P i \ E, T x ∂μ)) =
      (∑ i ∈ S,
        ImbalancedChen.F096AdditiveSwitch.K *
          (∫ x in P i, T x ∂μ)) -
      (∑ i ∈ S,
        ImbalancedChen.F096AdditiveSwitch.K *
          (∫ x in P i ∩ E, T x ∂μ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsplit i hi, mul_sub]

  have hcount :
      (∑ i ∈ S, count i) ≤
      (∑ i ∈ S,
        (A i -
          (ImbalancedChen.F096AdditiveSwitch.K0 -
            ImbalancedChen.F096AdditiveSwitch.K) * slope i)) -
      (∑ i ∈ S,
        ImbalancedChen.F096AdditiveSwitch.K *
          (∫ x in P i ∩ E, T x ∂μ)) := by
    calc
      _ ≤ ∑ i ∈ S,
          ImbalancedChen.F096AdditiveSwitch.K *
            (∫ x in P i \ E, T x ∂μ) :=
        Finset.sum_le_sum hComplementCount
      _ = _ := by rw [hsum]
      _ ≤ _ := by
        have hu := Finset.sum_le_sum hfull
        linarith

  have hmargin :
      ImbalancedChen.F096AdditiveSwitch.extra <
        ImbalancedChen.F096AdditiveSwitch.extraLower := by
    norm_num [ImbalancedChen.F096AdditiveSwitch.extra,
      ImbalancedChen.F096AdditiveSwitch.extraLower]

  have hcount4 :
      (∑ i ∈ S, count i) / 4 ≤
        ((∑ i ∈ S,
          (A i -
            (ImbalancedChen.F096AdditiveSwitch.K0 -
              ImbalancedChen.F096AdditiveSwitch.K) * slope i)) -
        (∑ i ∈ S,
          ImbalancedChen.F096AdditiveSwitch.K *
            (∫ x in P i ∩ E, T x ∂μ))) / 4 := by
    exact div_le_div_of_nonneg_right hcount (by norm_num)

  calc
    (∑ i ∈ S, count i) / 4 ≤
        ((∑ i ∈ S,
          (A i -
            (ImbalancedChen.F096AdditiveSwitch.K0 -
              ImbalancedChen.F096AdditiveSwitch.K) * slope i)) -
        (∑ i ∈ S,
          ImbalancedChen.F096AdditiveSwitch.K *
            (∫ x in P i ∩ E, T x ∂μ))) / 4 := hcount4
    _ ≤ (∑ i ∈ S,
          (A i -
            (ImbalancedChen.F096AdditiveSwitch.K0 -
              ImbalancedChen.F096AdditiveSwitch.K) * slope i)) / 4 -
        ImbalancedChen.F096AdditiveSwitch.crop0 -
        ImbalancedChen.F096AdditiveSwitch.crop1 -
        ImbalancedChen.F096AdditiveSwitch.extraLower := by
          linarith [hdeleted]
    _ < (∑ i ∈ S,
          (A i -
            (ImbalancedChen.F096AdditiveSwitch.K0 -
              ImbalancedChen.F096AdditiveSwitch.K) * slope i)) / 4 -
        ImbalancedChen.F096AdditiveSwitch.crop0 -
        ImbalancedChen.F096AdditiveSwitch.crop1 -
        ImbalancedChen.F096AdditiveSwitch.extra := by
          linarith [hmargin]


end ImbalancedChen.F096AdditiveCountBridge
