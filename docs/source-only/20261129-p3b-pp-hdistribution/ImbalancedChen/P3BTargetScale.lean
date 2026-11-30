import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Logarithmic mass scale at a fixed positive linear target

For fixed c>0, the integer target ceil(c*N) has source-mass scale
asymptotic to c times N/log N. This is an elementary real limit; no
prime-counting or sieve input occurs here.
-/

namespace ImbalancedChen.P3BTargetScale

noncomputable section
open Filter Topology

private theorem tendsto_natural_log :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_linear_argument {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hc

/-- The ceiling of a fixed positive linear target, divided by N,
converges to the linear coefficient. -/
theorem tendsto_ceil_const_mul_div_natCast {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ =>
      (Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
  have hceil := tendsto_nat_ceil_div_atTop.comp
    (tendsto_linear_argument hc)
  have hlimRaw := hceil.const_mul c
  have hlim : Tendsto (fun N : ℕ =>
      c * (((Nat.ceil (c * (N : ℝ)) : ℝ) /
        (c * (N : ℝ))))) atTop (𝓝 c) := by
    simpa only [mul_one, Function.comp_apply] using hlimRaw
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hNR, hc0]

/-- Logarithms of N and ceil(c*N) have the same scale. -/
theorem tendsto_log_ceil_const_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ =>
      Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hratio := tendsto_ceil_const_mul_div_natCast hc
  have hlogRatio : Tendsto (fun N : ℕ =>
      Real.log ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)))
      atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hratio
  have hsmall : Tendsto (fun N : ℕ =>
      Real.log ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      hlogRatio.mul (tendsto_natural_log.const_div_atTop (1 : ℝ))
  have hlim : Tendsto (fun N : ℕ => 1 +
      Real.log ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hsmall.const_add 1
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNR : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hcN : 0 < c * (N : ℝ) := mul_pos hc hNR
  have hceilNat : 0 < Nat.ceil (c * (N : ℝ)) := Nat.ceil_pos.mpr hcN
  have hceilR : (0 : ℝ) < (Nat.ceil (c * (N : ℝ)) : ℝ) := by
    exact_mod_cast hceilNat
  rw [Real.log_div hceilR.ne' hNR.ne']
  field_simp [(Real.log_pos hN1).ne']
  ring

/-- The natural mass scale at ceil(c*N) is asymptotic to c times the
natural mass scale at N. -/
theorem tendsto_massScale_ceil_const_mul_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ =>
      ((Nat.ceil (c * (N : ℝ)) : ℝ) /
          Real.log (Nat.ceil (c * (N : ℝ)) : ℝ)) /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (𝓝 c) := by
  have hnum := tendsto_ceil_const_mul_div_natCast hc
  have hden := tendsto_log_ceil_const_mul_div_log hc
  have hlimRaw := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hlimRaw' : Tendsto
      ((fun N : ℕ => (Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
        (fun N : ℕ =>
          Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) /
            Real.log (N : ℝ))) atTop (𝓝 c) := by
    simpa only [div_one] using hlimRaw
  have hlim : Tendsto (fun N : ℕ =>
      ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
        (Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) /
          Real.log (N : ℝ))) atTop (𝓝 c) := by
    apply hlimRaw'.congr'
    filter_upwards [] with N
    change
      ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
          (Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) /
            Real.log (N : ℝ)) =
        ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /
          (Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) /
            Real.log (N : ℝ))
    rfl
  apply hlim.congr'
  have hceilAtTop : Tendsto (fun N : ℕ => Nat.ceil (c * (N : ℝ)))
      atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_linear_argument hc)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hceilAtTop.eventually (eventually_ge_atTop (2 : ℕ))] with N hN hceilN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hC1 : (1 : ℝ) < (Nat.ceil (c * (N : ℝ)) : ℕ) := by
    exact_mod_cast (show 1 < Nat.ceil (c * (N : ℝ)) by omega)
  have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  have hlogC : Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) ≠ 0 :=
    (Real.log_pos hC1).ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hlogN, hlogC, hNR]

end
end ImbalancedChen.P3BTargetScale

#print axioms ImbalancedChen.P3BTargetScale.tendsto_ceil_const_mul_div_natCast
#print axioms ImbalancedChen.P3BTargetScale.tendsto_log_ceil_const_mul_div_log
#print axioms ImbalancedChen.P3BTargetScale.tendsto_massScale_ceil_const_mul_ratio
