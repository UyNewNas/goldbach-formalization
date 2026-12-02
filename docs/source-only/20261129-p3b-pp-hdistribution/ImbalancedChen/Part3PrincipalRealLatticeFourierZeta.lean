import ImbalancedChen.Part3PrincipalRealLatticeFourier
import ImbalancedChen.Part3PrincipalRealScalarSums

/-! Evaluation of the actual whole horizontal lattice Fourier coefficients
using the zero row and the exact positive-coordinate arithmetic sums. -/
namespace ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202

noncomputable section

open scoped UpperHalfPlane
open PrincipalRealPositiveC20261202 PrincipalRealScalarSums20261202
open Part3ActualRamanujanBesselNormalConvergence

theorem integerCRow_zero_eq_zeta (s : ℝ) (hs : 1 < s) (z : ℍ) :
    (integerCRow s z 0 : ℂ) = 2 * riemannZeta (2 * (s : ℂ)) * (z.im : ℂ) ^ (s : ℂ) := by
  have hζ : ((∑' d : ℕ+, ((d : ℕ) : ℝ) ^ (-(2 * s)) : ℝ) : ℂ) =
      riemannZeta (2 * (s : ℂ)) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      pnat_rpow_tsum_eq_zeta (2 * s) (by linarith only [hs])
  rw [integerCRow_zero_real s hs z]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cpow z.im_pos.le, hζ]
  ring

theorem realLatticeScalarFourier_zero (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) :
    realLatticeScalarFourier s y hy 0 =
      2 * riemannZeta (2 * (s : ℂ)) * (y : ℂ) ^ (s : ℂ) +
      2 * (riemannZeta (2 * (s : ℂ) - 1) *
        (((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((s : ℂ) - 1 / 2) / Complex.Gamma (s : ℂ)) *
          (y : ℂ) ^ (1 - (s : ℂ)))) := by
  rw [realLatticeScalarFourier_eq_rows s hs y hy 0, if_pos rfl,
    integerCRow_zero_eq_zeta s hs, positiveCScalarFourier_tsum_zero s hs y hy]
  rfl

theorem realLatticeScalarFourier_nonzero (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y)
    (n : ℤ) (hn : n ≠ 0) :
    realLatticeScalarFourier s y hy n =
      2 * ((2 * (Real.pi : ℂ) ^ (s : ℂ) / Complex.Gamma (s : ℂ)) *
        (Real.sqrt y : ℂ) * fourierBesselTerm (n.natAbs - 1) (s : ℂ) y 0) := by
  rw [realLatticeScalarFourier_eq_rows s hs y hy n, if_neg hn, zero_add,
    positiveCScalarFourier_tsum_nonzero s hs y hy n hn]

end
end ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202
