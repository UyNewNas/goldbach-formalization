import ImbalancedChen.Part3BrunWeights
import ImbalancedChen.Part3RoughAuxiliarySW
import AnalyticNumberTheory.Mertens.PartialSummation
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic

/-! The analytic profile and prime-projector facts used by the long-slot
bound. These estimates do not require auxiliary Siegel–Walfisz. -/

namespace ImbalancedChen.Part3.LongProfileSupport

noncomputable section
open Finset Part3 AnalyticNumberTheory.Mertens
open scoped BigOperators

theorem sampled_complex_variation_le {f : ℝ → ℂ} {a b R : ℝ} {L H : ℕ}
    (hL : a ≤ ((L + 1 : ℕ) : ℝ)) (hH : (H : ℝ) ≤ b) (hR : 0 ≤ R)
    (hv : eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal R) :
    (∑ n ∈ Ioc L (H - 1), ‖f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)‖) ≤ R := by
  have hI : Ioc L (H - 1) = Ico (L + 1) H := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hI]
  have hs := eVariationOn.sum_le_of_monotoneOn_Icc
    (f := f) (s := Set.Icc a b) (m := L + 1) (n := H) (u := fun n => (n : ℝ))
    (fun _ _ _ _ hij => Nat.cast_le.mpr hij)
    (fun i hi => ⟨hL.trans (Nat.cast_le.mpr hi.1), (Nat.cast_le.mpr hi.2).trans hH⟩)
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  have heq : ENNReal.ofReal (∑ n ∈ Ico (L + 1) H, ‖f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)‖) =
      ∑ n ∈ Ico (L + 1) H, edist (f ((n + 1 : ℕ) : ℝ)) (f (n : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => norm_nonneg _)]
    simp only [edist_dist, dist_eq_norm]
  exact heq.trans_le (hs.trans hv)

/-- The chart cutoffis monotone once the double logarithm reaches three. -/
theorem roughCutoff_mono_of_exp_exp_three {x y : ℝ}
    (hx : Real.exp (Real.exp 3) ≤ x) (hxy : x ≤ y) :
    x ^ (1 / (Real.log (Real.log x)) ^ 3) ≤ y ^ (1 / (Real.log (Real.log y)) ^ 3) := by
  have hxpos := (Real.exp_pos _).trans_le hx
  have hypos := hxpos.trans_le hxy
  have hlogx : Real.exp 3 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 3)) hx
  have hlogxpos := (Real.exp_pos _).trans_le hlogx
  have hlogxy := Real.log_le_log hxpos hxy
  have hlogypos := hlogxpos.trans_le hlogxy
  let a := Real.log (Real.log x)
  let b := Real.log (Real.log y)
  have ha : 3 ≤ a := by
    simpa only [a, Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hlogx
  have hab : a ≤ b := Real.log_le_log hlogxpos hlogxy
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 3).trans_le ha
  have hb0 := ha0.trans_le hab
  have hdiff : Real.log b - Real.log a ≤ (b - a) / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h
    convert h using 1
    field_simp
  have hdiff' : 3 * (Real.log b - Real.log a) ≤ b - a := by
    calc
      _ ≤ 3 * ((b - a) / a) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
      _ ≤ a * ((b - a) / a) :=
        mul_le_mul_of_nonneg_right ha (div_nonneg (sub_nonneg.mpr hab) ha0.le)
      _ = _ := by field_simp
  have hscaled : Real.exp a / a ^ 3 ≤ Real.exp b / b ^ 3 := by
    apply (Real.log_le_log_iff (div_pos (Real.exp_pos _) (pow_pos ha0 _))
      (div_pos (Real.exp_pos _) (pow_pos hb0 _))).mp
    rw [Real.log_div (Real.exp_pos a).ne' (pow_pos ha0 3).ne',
      Real.log_div (Real.exp_pos b).ne' (pow_pos hb0 3).ne', Real.log_exp, Real.log_exp,
      Real.log_pow, Real.log_pow]
    norm_num
    linarith
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hypos _)).mp
  rw [Real.log_rpow hxpos, Real.log_rpow hypos]
  change 1 / a ^ 3 * Real.log x ≤ 1 / b ^ 3 * Real.log y
  rw [← Real.exp_log hlogxpos, ← Real.exp_log hlogypos]
  change 1 / a ^ 3 * Real.exp a ≤ 1 / b ^ 3 * Real.exp b
  simpa only [div_mul_eq_mul_div, one_mul] using hscaled

/-- With all primes up to the cutoff, the indicator is the literal rough
coefficient used in the medium and prime-product branches. -/
theorem brunRoughIndicator_primesUpTo_eq_roughOneSlot (z n : ℕ) :
    (brunRoughIndicator (primesUpTo z) n : ℂ) = roughOneSlot (z : ℝ) n := by
  have hcut : ((primesUpTo z).filter fun p => p ∣ n).card = 0 ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (z : ℝ) < p := by
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro hn p hp hpn
      have hz : z < p := lt_of_not_ge fun hpz => hn (mem_primesUpTo.mpr ⟨hp, hpz⟩) hpn
      exact_mod_cast hz
    · intro hn p hp hpn
      obtain ⟨hprime, hpz⟩ := mem_primesUpTo.mp hp
      exact ((show (p : ℝ) ≤ z from Nat.cast_le.mpr hpz).not_gt (hn p hprime hpn))
  simp only [brunRoughIndicator, roughOneSlot]
  by_cases h : ((primesUpTo z).filter fun p => p ∣ n).card = 0
  · rw [if_pos h, if_pos (hcut.mp h)]
    norm_num
  · have hn : ¬ ∀ p : ℕ, p.Prime → p ∣ n → (z : ℝ) < p :=
      fun hp => h (hcut.mpr hp)
    rw [if_neg h, if_neg hn]
    norm_num

end
end ImbalancedChen.Part3.LongProfileSupport
