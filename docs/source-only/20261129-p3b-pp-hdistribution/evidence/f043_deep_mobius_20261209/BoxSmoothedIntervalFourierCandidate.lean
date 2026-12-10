import ImbalancedChen.Part3CommonIntervalFourier

/-! SOURCE ONLY, uncompiled. The actual double sum for the box-smoothed
interval coefficient, with both original interval factors retained.
The eventual row budget uses this bound on the nonzero cyclic frequencies.
No new geometric or chord estimate. -/
namespace ImbalancedChen.Part3
noncomputable section
open Finset
open scoped BigOperators
open ActualIntervalGeometricSumSourceOnly
open IntervalFourierChordLowerSourceOnly

/-- Exact normalized coefficient of the integer interval averaged over
shifts 0 <= h < H. The original Ioc endpoints are lo=L+1, hi=U+1. -/
theorem norm_boxSmoothedIntervalCoeff_le
    (q r lo hi H : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) (hrq : r < q)
    (hlo : lo ≤ hi) (hH : 0 < H) :
    ‖(q : ℂ)⁻¹ * (H : ℂ)⁻¹ *
      (∑ n ∈ Ico lo hi, ∑ h ∈ Ico 0 H,
        phaseAt ((r : ℝ) / q) (n+h))‖ ≤
      min (((hi-lo : ℕ) : ℝ)/q) (1/(2*((min r (q-r) : ℕ) : ℝ))) *
      min 1 ((q : ℝ)/(2*((min r (q-r) : ℕ) : ℝ)*(H : ℝ))) := by
  let a : ℝ := (r : ℝ)/q
  let t : ℝ := ((min r (q-r) : ℕ) : ℝ)
  let S : ℂ := ∑ n ∈ Ico lo hi, phaseAt a n
  let T : ℂ := ∑ h ∈ Ico 0 H, phaseAt a h
  have hAdd (n h : ℕ) : phaseAt a (n+h) = phaseAt a n * phaseAt a h := by
    unfold phaseAt
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hProd : (∑ n ∈ Ico lo hi, ∑ h ∈ Ico 0 H, phaseAt a (n+h)) = S*T := by
    calc
      _ = ∑ n ∈ Ico lo hi, phaseAt a n * T := by
        apply sum_congr rfl
        intro n _
        simp only [hAdd,T,mul_sum]
      _ = S*T := (sum_mul _ _ _).symm
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast (show 0 < min r (q-r) by omega)
  have hS : ‖S‖/(q : ℝ) ≤ min (((hi-lo : ℕ) : ℝ)/q) (1/(2*t)) :=
    normalized_interval_fourier_coeff_bound q r lo hi hq hr hrq hlo
  have hT : ‖T‖/(q : ℝ) ≤ min ((H : ℝ)/q) (1/(2*t)) := by
    simpa only [Nat.sub_zero] using
      normalized_interval_fourier_coeff_bound q r 0 H hq hr hrq (Nat.zero_le H)
  have hT' : ‖T‖/(H : ℝ) ≤ min 1 ((q : ℝ)/(2*t*(H : ℝ))) := by
    apply le_min
    · calc
        _ = (‖T‖/(q : ℝ))*((q : ℝ)/H) := by field_simp [hqr.ne', hHr.ne']
        _ ≤ ((H : ℝ)/q)*((q : ℝ)/H) :=
          mul_le_mul_of_nonneg_right ((le_min_iff.mp hT).1) (by positivity)
        _ = 1 := by field_simp [hqr.ne', hHr.ne']
    · calc
        _ = (‖T‖/(q : ℝ))*((q : ℝ)/H) := by field_simp [hqr.ne', hHr.ne']
        _ ≤ (1/(2*t))*((q : ℝ)/H) :=
          mul_le_mul_of_nonneg_right ((le_min_iff.mp hT).2) (by positivity)
        _ = _ := by field_simp [ht.ne', hHr.ne'] <;> ring
  change ‖(q : ℂ)⁻¹ * (H : ℂ)⁻¹ *
    (∑ n ∈ Ico lo hi, ∑ h ∈ Ico 0 H, phaseAt a (n+h))‖ ≤ _
  rw [hProd]
  calc
    _ = (‖S‖/(q : ℝ))*(‖T‖/(H : ℝ)) := by
      simp only [norm_mul, norm_inv, Complex.norm_natCast]
      ring
    _ ≤ _ := mul_le_mul hS hT' (by positivity)
      ((show 0 ≤ ‖S‖/(q : ℝ) by positivity).trans hS)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.norm_boxSmoothedIntervalCoeff_le
