import ImbalancedChen.Part5OriginalU34H248MainMajorant
import ImbalancedChen.Part5OriginalU34H430HarmonicMean

/-! Complete ordinary-main numerical costs in the original H248 ledger.
Three affine intervals, with the shared U4 prefix evaluated only once.
The delayed correction above five is included in the first interval. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory Filter
open Part5OriginalUpsilon5CausalDictionary (a)
open P5OriginalCoefficientArithmetic (savedU3 savedU4)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000

private theorem piece_le_majorCost
    (α β l u : ℝ) (d lo hi : ℚ)
    (hα : 0 < α) (hβ : β < 0) (hl : 0 < l) (hlu : l ≤ u)
    (hAffine : ∀ t ∈ Icc l u, mainResidual t = α+β*t)
    (hlo : (α+β*u)/a = (lo:ℝ))
    (hhi : (α+β*l)/a = (hi:ℝ))
    (hd : α/a = (d:ℝ))
    (h3 : 3 ≤ lo) (hord : lo ≤ hi) (hmax : hi ≤ 11/2)
    (hpos : hi < d) (h5 : lo ≤ 5) :
    (∫ t in l..u, mainOrdinary t) ≤ (4/α)*(majorCost d lo hi:ℝ) := by
  have h3R : (3:ℝ) ≤ (lo:ℝ) := by exact_mod_cast h3
  have hordR : (lo:ℝ) ≤ hi := by exact_mod_cast hord
  have hmaxR : (hi:ℝ) ≤ 11/2 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hmax
  have hposR : (hi:ℝ) < d := by exact_mod_cast hpos
  have hposlo : 0 < lo := by linarith
  rw [mainOrdinary_affine_integral_eq α β l u hα hβ hl hlu hAffine (by rw [hlo]; exact h3R),
    hlo,hhi,hd]
  exact mul_le_mul_of_nonneg_left
    ((actual_weighted_le_major (d:ℝ) (lo:ℝ) (hi:ℝ) h3R hordR hmaxR hposR).trans
      (majorCost_sound d lo hi hposlo hord hpos h5))
    (div_nonneg (by norm_num) hα.le)

private theorem A_rat :
    8 * majorCost (2500/417) (64375/13344) (4583/834) ≤ (11470507561981:ℚ)/10^12 := by
  decide_cbv

private theorem C_rat :
    (256/57:ℚ) * majorCost (11875/1112) (12025/3336) (64375/13344) ≤
      (2591073512473:ℚ)/10^12 := by
  decide_cbv

private theorem E_rat :
    (256/57:ℚ) * majorCost (11875/1112) (11875/3892) (12025/3336) ≤
      (1114211447587:ℚ)/10^12 := by
  decide_cbv

theorem mainOrdinary_A_le :
    (∫ t in a..(25/128:ℝ), mainOrdinary t) ≤ (11470507561981:ℝ)/10^12 := by
  have h := piece_le_majorCost (1/2) (-1/2) a (25/128)
    (2500/417) (64375/13344) (4583/834)
    (by norm_num) (by norm_num) (by norm_num [a]) (by norm_num [a])
    (by intro t ht; exact mainResidual_eq_A_branch t (ht.2.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := (Rat.cast_le (K:=ℝ)).mpr A_rat
  push_cast at hc
  norm_num only [show (4:ℝ)/(1/2)=8 by norm_num] at h
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using h.trans hc

theorem mainOrdinary_C_le :
    (∫ t in (25/128:ℝ)..(59/250:ℝ), mainOrdinary t) ≤ (2591073512473:ℝ)/10^12 := by
  have h := piece_le_majorCost (57/64) (-5/2) (25/128) (59/250)
    (11875/1112) (12025/3336) (64375/13344)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ (25/128:ℝ)).trans ht.1))
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := (Rat.cast_le (K:=ℝ)).mpr C_rat
  push_cast at hc
  norm_num only [show (4:ℝ)/(57/64)=256/57 by norm_num] at h
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using h.trans hc

theorem mainOrdinary_E_le :
    (∫ t in (59/250:ℝ)..(57/224:ℝ), mainOrdinary t) ≤ (1114211447587:ℝ)/10^12 := by
  have h := piece_le_majorCost (57/64) (-5/2) (59/250) (57/224)
    (11875/1112) (11875/3892) (12025/3336)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ (59/250:ℝ)).trans ht.1))
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := (Rat.cast_le (K:=ℝ)).mpr E_rat
  push_cast at hc
  norm_num only [show (4:ℝ)/(57/64)=256/57 by norm_num] at h
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow] using h.trans hc

private theorem ordinary_integrable (l u : ℝ) (hl : a ≤ l) (hu : u ≤ 1/3) (hlu : l ≤ u) :
    IntervalIntegrable mainOrdinary volume l u :=
  ((continuousOn_branchOrdinary continuous_mainResidual (fun _ ht => mainResidual_bounds ht)).mono
    (fun _ ht => ⟨hl.trans ht.1,ht.2.trans hu⟩)).intervalIntegrable_of_Icc hlu

theorem U4_mainOrdinary_le :
    (∫ t in Ico a (59/250:ℝ), mainOrdinary t) ≤ (14061581074454:ℝ)/10^12 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [a] : a ≤ (59/250:ℝ))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ordinary_integrable a (25/128) le_rfl (by norm_num) (by norm_num [a]))
    (ordinary_integrable (25/128) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [mainOrdinary_A_le,mainOrdinary_C_le]

theorem U3_mainOrdinary_le :
    (∫ t in Ico a tailCutoff, mainOrdinary t) ≤ (15175792522041:ℝ)/10^12 := by
  have h4 := U4_mainOrdinary_le
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [a] : a ≤ (59/250:ℝ))] at h4
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [a,tailCutoff] : a ≤ tailCutoff)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ordinary_integrable a (59/250) le_rfl (by norm_num) (by norm_num [a]))
    (ordinary_integrable (59/250) tailCutoff (by norm_num [a]) (by norm_num [tailCutoff]) (by norm_num [tailCutoff]))]
  change (∫ t in a..(59/250:ℝ), mainOrdinary t) +
    (∫ t in (59/250:ℝ)..(57/224:ℝ), mainOrdinary t) ≤ _
  linarith only [h4,mainOrdinary_E_le]

/-- Both literal original H248 saved cost inequalities, with every
ordinary, table correction, and ideal-tail numerical premise discharged. -/
theorem U34H248_original_saved :
    (∫ t in Ico a (1/3:ℝ), U3H248Coefficient t) ≤ savedU3 ∧
      (∫ t in Ico a (59/250:ℝ), U4H248Coefficient t) ≤ savedU4 := by
  apply U34H248_saved_of_ordinaryMain
  · apply U3_mainOrdinary_le.trans
    norm_num [savedU3]
  · apply U4_mainOrdinary_le.trans
    norm_num [savedU4]

/-- The saved H248 endpoints bound the two actual prime harmonic sums with
one threshold, including the entire ideal tail in the U3 sum. -/
theorem eventually_U34H248_nativeHarmonic_le_saved (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      nativeHarmonic N (1/3) U3H248Coefficient ≤ savedU3 + δ ∧
      nativeHarmonic N (59/250) U4H248Coefficient ≤ savedU4 + δ := by
  obtain ⟨h₃, h₄⟩ := U34H248_original_saved
  filter_upwards [tendsto_U3H248_nativeHarmonic.eventually_lt_const
      (h₃.trans_lt (lt_add_of_pos_right _ hδ)),
    tendsto_U4H248_nativeHarmonic.eventually_lt_const
      (h₄.trans_lt (lt_add_of_pos_right _ hδ))] with N h₃ h₄
  exact ⟨h₃.le, h₄.le⟩

end
end ImbalancedChen.Part5UpperTables.OriginalU34
