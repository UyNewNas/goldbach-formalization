import ImbalancedChen.Part5OriginalU34H430Integrable
import ImbalancedChen.Part5OriginalU34H430TableOrder

/-!
A local, proof-term bridge from literal H248<=H430 table ordering to
the original U3/U4 H430 signed upper COST. This proves only order and
integrability of exact historical integrals; no table-saving magnitude,
selected-history soundness, AP/count license, or h34 is claimed.
-/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary
open Part5UpperTables

def U3H248Coefficient (t : ℝ) : ℝ :=
  (Iio tailCutoff).indicator (branchCoefficient H248Numerators mainResidual) t +
    (Ici tailCutoff).indicator (branchCoefficient H248Numerators tailResidual) t

def U4H248Coefficient : ℝ → ℝ :=
  branchCoefficient H248Numerators mainResidual

private theorem branchWeight_nonneg {r : ℝ → ℝ}
    (hR : ∀ t ∈ coordinateInterval, (11 / 192 : ℝ) ≤ r t ∧ r t ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ coordinateInterval) :
    0 ≤ branchWeight r t := by
  have hrp : 0 < r t := lt_of_lt_of_le (by norm_num) (hR t ht).1
  have htp : 0 < t := lt_of_lt_of_le (by norm_num [a]) ht.1
  dsimp [branchWeight]
  positivity

/-- Because the upper H table increases, its (A-H)*W cost decreases. -/
theorem branchCoefficient_H430_le_H248 {r : ℝ → ℝ}
    (hR : ∀ t ∈ coordinateInterval, (11 / 192 : ℝ) ≤ r t ∧ r t ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ coordinateInterval) :
    branchCoefficient H430Numerators r t ≤
      branchCoefficient H248Numerators r t := by
  have htable := H248_upperRoot_le_H430_upperRoot (r t / a)
  have hW := branchWeight_nonneg hR ht
  dsimp [branchCoefficient]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left htable _) hW

theorem integrableOn_U3H248Coefficient_closed :
    IntegrableOn U3H248Coefficient coordinateInterval := by
  exact ((integrableOn_branchCoefficient continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht) H248Numerators).indicator measurableSet_Iio).add
    ((integrableOn_branchCoefficient continuous_tailResidual
      (fun _ ht => tailResidual_bounds ht) H248Numerators).indicator measurableSet_Ici)

theorem integrableOn_U3H248Coefficient :
    IntegrableOn U3H248Coefficient (Ico a (1 / 3 : ℝ)) :=
  integrableOn_U3H248Coefficient_closed.mono_set Ico_subset_Icc_self

theorem integrableOn_U4H248Coefficient :
    IntegrableOn U4H248Coefficient (Ico a (59 / 250 : ℝ)) := by
  apply (integrableOn_branchCoefficient continuous_mainResidual
    (fun _ ht => mainResidual_bounds ht) H248Numerators).mono_set
  intro t ht
  exact ⟨ht.1, ht.2.le.trans (by norm_num)⟩

theorem U3H430Coefficient_le_U3H248Coefficient
    {t : ℝ} (ht : t ∈ Ico a (1 / 3 : ℝ)) :
    U3H430Coefficient t ≤ U3H248Coefficient t := by
  have hcoord : t ∈ coordinateInterval := ⟨ht.1, ht.2.le⟩
  by_cases h : t < tailCutoff
  · have hc := branchCoefficient_H430_le_H248
      (r := mainResidual) (fun _ hq => mainResidual_bounds hq) hcoord
    simpa [U3H430Coefficient, U3H248Coefficient, h, not_le.mpr h] using hc
  · have hh : tailCutoff ≤ t := le_of_not_gt h
    have hc := branchCoefficient_H430_le_H248
      (r := tailResidual) (fun _ hq => tailResidual_bounds hq) hcoord
    simpa [U3H430Coefficient, U3H248Coefficient, h, hh] using hc

theorem U4H430Coefficient_le_U4H248Coefficient
    {t : ℝ} (ht : t ∈ Ico a (59 / 250 : ℝ)) :
    U4H430Coefficient t ≤ U4H248Coefficient t := by
  have hcoord : t ∈ coordinateInterval := ⟨ht.1, ht.2.le.trans (by norm_num)⟩
  simpa [U4H430Coefficient, U4H248Coefficient] using
    (branchCoefficient_H430_le_H248
      (r := mainResidual) (fun _ hq => mainResidual_bounds hq) hcoord)

theorem U3H430_integral_le_U3H248 :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) ≤
    (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) := by
  apply setIntegral_mono_on integrableOn_U3H430Coefficient
    integrableOn_U3H248Coefficient measurableSet_Ico
  intro t ht
  exact U3H430Coefficient_le_U3H248Coefficient ht

theorem U4H430_integral_le_U4H248 :
    (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) ≤
    (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) := by
  apply setIntegral_mono_on integrableOn_U4H430Coefficient
    integrableOn_U4H248Coefficient measurableSet_Ico
  intro t ht
  exact U4H430Coefficient_le_U4H248Coefficient ht

theorem U34H430_integrals_le_H248 :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
      (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) ≤
    (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
      (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) := by
  exact add_le_add U3H430_integral_le_U3H248 U4H430_integral_le_U4H248


/-- The exact signed table saving at one prime coordinate. -/
def branchTableGain (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  (upperRoot H430Numerators (r t / a) -
    upperRoot H248Numerators (r t / a)) * branchWeight r t

theorem branchTableGain_eq_difference (r : ℝ → ℝ) (t : ℝ) :
    branchTableGain r t =
      branchCoefficient H248Numerators r t -
        branchCoefficient H430Numerators r t := by
  unfold branchTableGain branchCoefficient
  ring

def U3H430TableGain (t : ℝ) : ℝ :=
  (Iio tailCutoff).indicator (branchTableGain mainResidual) t +
    (Ici tailCutoff).indicator (branchTableGain tailResidual) t

def U4H430TableGain : ℝ → ℝ := branchTableGain mainResidual

theorem U3H430TableGain_eq_difference (t : ℝ) :
    U3H430TableGain t = U3H248Coefficient t - U3H430Coefficient t := by
  by_cases h : t < tailCutoff
  · simpa [U3H430TableGain, U3H248Coefficient, U3H430Coefficient, h,
      not_le.mpr h] using (branchTableGain_eq_difference mainResidual t)
  · have hh : tailCutoff ≤ t := le_of_not_gt h
    simpa [U3H430TableGain, U3H248Coefficient, U3H430Coefficient, h, hh]
      using (branchTableGain_eq_difference tailResidual t)

theorem U4H430TableGain_eq_difference (t : ℝ) :
    U4H430TableGain t = U4H248Coefficient t - U4H430Coefficient t := by
  exact branchTableGain_eq_difference mainResidual t

theorem U3H430TableGain_integral_eq_difference :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) =
    (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) -
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) := by
  calc
    _ = ∫ t in Ico a (1 / 3 : ℝ),
        U3H248Coefficient t - U3H430Coefficient t := by
          apply setIntegral_congr_fun measurableSet_Ico
          intro t _
          exact U3H430TableGain_eq_difference t
    _ = _ := integral_sub integrableOn_U3H248Coefficient
      integrableOn_U3H430Coefficient

theorem U4H430TableGain_integral_eq_difference :
    (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) =
    (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) -
    (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) := by
  calc
    _ = ∫ t in Ico a (59 / 250 : ℝ),
        U4H248Coefficient t - U4H430Coefficient t := by
          apply setIntegral_congr_fun measurableSet_Ico
          intro t _
          exact U4H430TableGain_eq_difference t
    _ = _ := integral_sub integrableOn_U4H248Coefficient
      integrableOn_U4H430Coefficient

/-- This is a type-correct interface for the remaining strict numeric
certificate. The hLower/h34 result is NOT asserted here. -/
theorem U34H430_saved_cost_of_strict_integral_certificate (required : ℝ)
    (hNumeric : required <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
      (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t)) :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
      (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) + required <
    (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
      (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) := by
  rw [U3H430TableGain_integral_eq_difference,
    U4H430TableGain_integral_eq_difference] at hNumeric
  linarith


end
end ImbalancedChen.Part5UpperTables.OriginalU34
