import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
SOURCE ONLY, 2026-10-24; uncompiled.

This is the horizontal Fourier energy identity for a genuinely periodic
function on a period-one cusp cross-section.  `fourierCoeffOn` is defined in
Mathlib by lifting the function on `(0,1]` to `UnitAddCircle`, so every
coefficient here is an actual normalized-Haar circle coefficient.  No
automorphic spectral expansion or Maass coefficient is assumed.
-/

noncomputable section

namespace P3CuspHorizontalDerivativeParsevalSourceOnly

open MeasureTheory
open scoped Interval

private theorem unit_interval_pos : (0 : ℝ) < 1 := zero_lt_one

/-- The horizontal derivative of a period-one function has zero Fourier
coefficient at frequency zero.  This is the fundamental theorem of calculus,
not a zero-mode hypothesis. -/
theorem derivative_zero_coefficient
    (f g : ℝ → ℂ)
    (hderiv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt f (g x) x)
    (hperiod : f 1 = f 0)
    (hint : IntervalIntegrable g volume 0 1) :
    _root_.fourierCoeffOn unit_interval_pos g 0 = 0 := by
  have hftc : (∫ x in (0 : ℝ)..1, g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    exact sub_eq_zero.mpr hperiod
  rw [_root_.fourierCoeffOn_eq_integral g 0 unit_interval_pos]
  simpa using hftc

/-- On every integer mode, the coefficient of the actual horizontal
derivative is `2πin` times the coefficient of the periodic function.  The
zero mode uses the preceding fundamental-theorem calculation. -/
theorem derivative_fourier_coefficient
    (f g : ℝ → ℂ)
    (hderiv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt f (g x) x)
    (hperiod : f 1 = f 0)
    (hint : IntervalIntegrable g volume 0 1) (n : ℤ) :
    _root_.fourierCoeffOn unit_interval_pos g n =
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        _root_.fourierCoeffOn unit_interval_pos f n := by
  by_cases hn : n = 0
  · subst n
    simpa using derivative_zero_coefficient f g hderiv hperiod hint
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        · exact Complex.I_ne_zero
      · exact hnC
    have h := _root_.fourierCoeffOn_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) unit_interval_pos hn hderiv hint
    have h' : _root_.fourierCoeffOn unit_interval_pos f n =
        1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          (-_root_.fourierCoeffOn unit_interval_pos g n) := by
      simpa [hperiod] using h
    field_simp [hden] at h'
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h'.symm

end P3CuspHorizontalDerivativeParsevalSourceOnly
end
