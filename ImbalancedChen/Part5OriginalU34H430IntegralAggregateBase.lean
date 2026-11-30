import ImbalancedChen.Part5OriginalU34H430IntegralOrder

/-!
Reusable integrability layer for aggregating the original H248→H430
U3/U4 finite-cell certificates.  This file adds no numerical or historical
hypothesis: it only packages integrability already proved for the literal
H248/H430 coefficient functions and their exact difference.
-/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)

theorem integrableOn_main_table_gain_exact :
    IntegrableOn (branchTableGain mainResidual) coordinateInterval := by
  have h : IntegrableOn
      (fun t => branchCoefficient H248Numerators mainResidual t -
        branchCoefficient H430Numerators mainResidual t)
      coordinateInterval :=
    (integrableOn_branchCoefficient continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht) H248Numerators).sub
    (integrableOn_branchCoefficient continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht) H430Numerators)
  have heq :
      (fun t => branchCoefficient H248Numerators mainResidual t -
        branchCoefficient H430Numerators mainResidual t) =
      branchTableGain mainResidual := by
    funext t
    exact (branchTableGain_eq_difference mainResidual t).symm
  rw [← heq]
  exact h

theorem integrableOn_tail_table_gain_exact :
    IntegrableOn (branchTableGain tailResidual) coordinateInterval := by
  have h : IntegrableOn
      (fun t => branchCoefficient H248Numerators tailResidual t -
        branchCoefficient H430Numerators tailResidual t)
      coordinateInterval :=
    (integrableOn_branchCoefficient continuous_tailResidual
      (fun _ ht => tailResidual_bounds ht) H248Numerators).sub
    (integrableOn_branchCoefficient continuous_tailResidual
      (fun _ ht => tailResidual_bounds ht) H430Numerators)
  have heq :
      (fun t => branchCoefficient H248Numerators tailResidual t -
        branchCoefficient H430Numerators tailResidual t) =
      branchTableGain tailResidual := by
    funext t
    exact (branchTableGain_eq_difference tailResidual t).symm
  rw [← heq]
  exact h

theorem intervalIntegrable_main_table_gain_exact (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (1 / 3 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable (branchTableGain mainResidual) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply integrableOn_main_table_gain_exact.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.le.trans hu⟩

theorem intervalIntegrable_tail_table_gain_exact (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (1 / 3 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable (branchTableGain tailResidual) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply integrableOn_tail_table_gain_exact.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.le.trans hu⟩

theorem integrableOn_U3H430TableGain_exact :
    IntegrableOn U3H430TableGain (Ico a (1 / 3 : ℝ)) := by
  have h := integrableOn_U3H248Coefficient.sub integrableOn_U3H430Coefficient
  have heq :
      (fun t => U3H248Coefficient t - U3H430Coefficient t) =
        U3H430TableGain := by
    funext t
    exact (U3H430TableGain_eq_difference t).symm
  rw [← heq]
  exact h

theorem integrableOn_U4H430TableGain_exact :
    IntegrableOn U4H430TableGain (Ico a (59 / 250 : ℝ)) := by
  have h := integrableOn_U4H248Coefficient.sub integrableOn_U4H430Coefficient
  have heq :
      (fun t => U4H248Coefficient t - U4H430Coefficient t) =
        U4H430TableGain := by
    funext t
    exact (U4H430TableGain_eq_difference t).symm
  rw [← heq]
  exact h

theorem intervalIntegrable_U3H430TableGain_exact (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (1 / 3 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable U3H430TableGain volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply integrableOn_U3H430TableGain_exact.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.trans_le hu⟩

theorem intervalIntegrable_U4H430TableGain_exact (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (59 / 250 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable U4H430TableGain volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply integrableOn_U4H430TableGain_exact.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.trans_le hu⟩

end
end ImbalancedChen.Part5UpperTables.OriginalU34
