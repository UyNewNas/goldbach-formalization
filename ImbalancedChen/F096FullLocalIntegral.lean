import ImbalancedChen.F096FullFibrePrimitive
import ImbalancedChen.Certificates.PairedFibreIntegral

/-!
SOURCE_ONLY / NOT_ROOT_ACCEPTED until canonical module replay.
F096: original full-fibre moving-wall integral, in Chen-quarter units.
This uses the existing inner triangular fibre integral with upper wall u,
not the fixed Z used in the extra-gain certificate.
-/
namespace ImbalancedChen.F096FullFibre

noncomputable section
open MeasureTheory Set
open scoped Interval
open ImbalancedChen.Certificates

def fullLocalIntegral (K a tl tr ul ur : ℝ) : ℝ :=
  (K/8) * ∫ t in tl..tr, ∫ u in ul..ur,
    ∫ z in a..u, ∫ w in a..z, pairedFibreKernel t u z w

theorem fullLocalIntegral_eq (K : ℝ) {a tl tr ul ur : ℝ}
    (ha : 0<a) (htl : 0<tl) (htr : 0<tr)
    (hal : a≤ul) (hlr : ul≤ur) :
    fullLocalIntegral K a tl tr ul ur =
      (K/8)*Real.log (tr/tl)*
      (Real.log (ur/ul)/a+(Real.log (ur/a)+2)/ur-(Real.log (ul/a)+2)/ul) := by
  unfold fullLocalIntegral pairedFibreKernel
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [integral_one_div_of_pos htl htr]
  have hEq : (∫ u in ul..ur, (1/u) *
      (∫ z in a..u, (1/z^2) * (∫ w in a..z, 1/w))) =
      ∫ u in ul..ur, profile a u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hlr] at hu
    have hau : a≤u := hal.trans hu.1
    change (1/u) * (∫ z in a..u, (1/z^2) * (∫ w in a..z, 1/w)) = profile a u
    rw [pairedFibreIntegral_eq_iterated ha hau,pairedFibreIntegral_eq ha hau]
    rfl
  rw [hEq,integral_profile ha (ha.trans_le hal) hlr]
  ring

end
end ImbalancedChen.F096FullFibre
