import ImbalancedChen.P3BM001ActualMeanBudget
import ImbalancedChen.P3BM001ActualSmoothMean

/-!
# The original M-001 mean estimate on the common smooth carrier

This is `ana:mean`: the original finite S1 square has the Gram main term
and an error of size (U^2 (\log x)^{52}/Y). The fixed cutoff is the same
in the q weight, the m weight, and its zero-frequency integral.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open MeasureTheory

/-- The actual dispersion mean with the original alpha and Lambda
coefficients and the primitive q carrier. The constant precedes all
admissible atoms and dyadic blocks. -/
theorem actualDyadicDispersionS1_fixedCutoff_mean_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℕ) (sigma kappa c0 : ℝ), 0 ≤ sigma →
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a →
      ∀ j k : ℕ,
        ‖(actualDyadicDispersionS1 a j k GevreyCutoff.cutoff : ℂ) -
            ((a.V * ∫ t : ℝ, GevreyCutoff.cutoff t : ℝ) : ℂ) *
              mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
                (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
                (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1))‖ ≤
          C * a.U^2 * (Real.log a.scale)^52 / (a.Q1 * (2 : ℝ)^j) := by
  obtain ⟨C, hC, hcount⟩ := fixedCutoff_meanCoprimeRemainder_abs_le
  have hlog : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine ⟨C * (320 * (3 + Real.log 8)^52), by positivity, ?_⟩
  intro B sigma kappa c0 hsigma a hAdm j k
  have hpsi (t : ℝ) : |GevreyCutoff.cutoff t| ≤ 1 := by
    have ht := GevreyCutoff.cutoff_mem_Icc t
    simpa only [abs_of_nonneg ht.1] using ht.2
  have hV : 0 < a.V := zero_lt_one.trans_le hAdm.2.1
  have h := actualDyadicDispersionS1_sub_main_norm_log_le_of_scalar a j k
    GevreyCutoff.cutoff (a.V * ∫ t : ℝ, GevreyCutoff.cutoff t) C
    hsigma hAdm hpsi hC.le (hcount a.V hV)
  convert h using 1
  ring

end
end ImbalancedChen.Part3.M001
