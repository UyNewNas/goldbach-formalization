import ImbalancedChen.Part5OriginalU34H248MainCorrection
import ImbalancedChen.Part5OriginalU34H248TailCertificate
import ImbalancedChen.P5OriginalCoefficientArithmetic

/-! Consume the actual certified H248 correction and ideal tail.
The only remaining baseline numerical inputs are ordinary main integrals,
at the original saved endpoints, without a new count hypothesis. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
open P5OriginalCoefficientArithmetic (savedU3 savedU4)

def mainOrdinary (t : ℝ) : ℝ :=
  upperAmplitude (rootArgument mainResidual t) * branchWeight mainResidual t

private theorem main_integral_eq_sub (S : Set ℝ) (hS : MeasurableSet S)
    (hsub : S ⊆ coordinateInterval) :
    (∫ t in S, branchCoefficient H248Numerators mainResidual t) =
      (∫ t in S, mainOrdinary t) - ∫ t in S, mainCorrection t := by
  have ho : IntegrableOn mainOrdinary S :=
    ((continuousOn_branchOrdinary continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht)).integrableOn_compact isCompact_Icc).mono_set hsub
  have hc : IntegrableOn mainCorrection S :=
    (integrableOn_upperRoot_mul H248Numerators (continuous_mainResidual.div_const a).measurable
      measurableSet_Icc (integrableOn_branchWeight continuous_mainResidual
        (fun _ ht => mainResidual_bounds ht))).mono_set hsub
  calc
    _ = ∫ t in S, mainOrdinary t-mainCorrection t := by
      apply setIntegral_congr_fun hS
      intro t _
      unfold branchCoefficient mainOrdinary mainCorrection
      ring
    _ = _ := integral_sub ho hc

/-- All H248 table correction and ideal-tail obligations are now discharged.
These exact remaining ordinary budgets retain the original saved coefficients. -/
theorem U34H248_saved_of_ordinaryMain
    (h3 : (∫ t in Ico a tailCutoff, mainOrdinary t) ≤
      savedU3-(514576956:ℝ)/10^8+(91397215407:ℝ)/10^13)
    (h4 : (∫ t in Ico a (59/250:ℝ), mainOrdinary t) ≤
      savedU4+(28981686185:ℝ)/10^13) :
    (∫ t in Ico a (1/3:ℝ), U3H248Coefficient t) ≤ savedU3 ∧
      (∫ t in Ico a (59/250:ℝ), U4H248Coefficient t) ≤ savedU4 := by
  have hsub3 : Ico a tailCutoff ⊆ coordinateInterval := fun t ht =>
    ⟨ht.1,ht.2.le.trans (by norm_num [tailCutoff])⟩
  have hsub4 : Ico a (59/250:ℝ) ⊆ coordinateInterval := fun t ht =>
    ⟨ht.1,ht.2.le.trans (by norm_num)⟩
  have ht := U3H248_integral_le_main_add_certifiedTail
  rw [main_integral_eq_sub _ measurableSet_Ico hsub3] at ht
  constructor
  · linarith only [ht,h3,U3H248_mainCorrection_ge]
  · unfold U4H248Coefficient
    rw [main_integral_eq_sub _ measurableSet_Ico hsub4]
    linarith only [h4,U4H248_mainCorrection_ge]

end
end ImbalancedChen.Part5UpperTables.OriginalU34
