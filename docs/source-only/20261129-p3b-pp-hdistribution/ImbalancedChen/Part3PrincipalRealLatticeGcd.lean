import ImbalancedChen.Part3PrimitiveEisensteinInitialSeed
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The actual unrestricted real Eisenstein lattice split by the positive
gcd of its integer row. The zero row contributes zero, and the primitive
term carries its original half normalization. -/

namespace ImbalancedChen.Part3.PrincipalRealLatticeGcd20261202

noncomputable section
open EisensteinSeries Complex
open scoped UpperHalfPlane
open RealEisensteinSeedConvergence PrimitiveEisensteinParameterAnalytic

private theorem seed_nsmul (r : ℝ) (z : ℍ) (a : ℕ)
    (v : Fin 2 → ℤ) :
    seed r z (a • v) = (a : ℝ) ^ (-(2 * r)) * seed r z v := by
  have hlin : (((a • v) 0 : ℤ) : ℂ) * (z : ℂ) + (((a • v) 1 : ℤ) : ℂ) =
      (a : ℂ) * ((v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  simp only [seed, hlin, norm_mul, Complex.norm_natCast]
  rw [Real.mul_rpow (Nat.cast_nonneg a) (norm_nonneg _)]
  ring

private theorem seed_zero (r : ℝ) (hr : 1 < r) (z : ℍ) :
    seed r z (0 : Fin 2 → ℤ) = 0 := by
  have he : -(2 * r) ≠ 0 := by linarith
  simp [seed, Real.zero_rpow he]

private theorem seed_gcd_fibre (r : ℝ) (hr : 1 < r) (z : ℍ) (a : ℕ) :
    (∑' v : gammaSet 1 a 0, seed r z v.1) =
      (a : ℝ) ^ (-(2 * r)) * ∑' v : PrimitivePair, seed r z v.1 := by
  by_cases ha : a = 0
  · subst a
    have hz (v : gammaSet 1 0 0) : v.1 = 0 := by
      simpa only [zero_smul] using gammaSet_eq_gcd_mul_divIntMap v.2
    have he : -(2 * r) ≠ 0 := by linarith
    simp only [hz, seed_zero r hr z, tsum_zero, Nat.cast_zero, Real.zero_rpow he, zero_mul]
  · let : NeZero a := ⟨ha⟩
    rw [← tsum_mul_left, ← (gammaSetDivGcdEquiv a).tsum_eq
      (fun v : PrimitivePair => (a : ℝ) ^ (-(2 * r)) * seed r z v.1)]
    apply tsum_congr
    intro v
    have hv : v.1 = a • ((gammaSetDivGcdEquiv a) v).1 :=
      gammaSet_eq_gcd_mul_divIntMap v.2
    exact (congrArg (seed r z) hv).trans (seed_nsmul r z a _)

/-- The full lattice separates into the original positive-content weights
and the original primitive rows, without deleting either row sign. -/
theorem real_lattice_seed_tsum_gcd (r : ℝ) (hr : 1 < r) (z : ℍ) :
    (∑' v : Fin 2 → ℤ, seed r z v) =
      (∑' a : ℕ, (a : ℝ) ^ (-(2 * r))) * ∑' v : PrimitivePair, seed r z v.1 := by
  let e := gammaSetDivGcdSigmaEquiv.symm
  have hsum := e.summable_iff.mpr (seed_summable r hr z)
  have rows : Summable (fun p : Σ a : ℕ, gammaSet 1 a 0 => seed r z p.2.1) := hsum
  calc
    _ = ∑' p : Σ a : ℕ, gammaSet 1 a 0, seed r z p.2.1 := (e.tsum_eq (seed r z)).symm
    _ = ∑' a : ℕ, ∑' v : gammaSet 1 a 0, seed r z v.1 := rows.tsum_sigma
    _ = ∑' a : ℕ, (a : ℝ) ^ (-(2 * r)) * ∑' v : PrimitivePair, seed r z v.1 :=
      tsum_congr (seed_gcd_fibre r hr z)
    _ = _ := tsum_mul_right

private theorem real_content_sum_eq_zeta (r : ℝ) (hr : 1 < r) :
    ((∑' a : ℕ, (a : ℝ) ^ (-(2 * r)) : ℝ) : ℂ) = riemannZeta (2 * (r : ℂ)) := by
  have hs : 1 < (2 * (r : ℂ)).re := by
    rw [show (2 * (r : ℂ)).re = 2 * r by norm_num [Complex.mul_re]]
    linarith
  rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_cpow hs]
  apply tsum_congr
  intro a
  rw [Complex.ofReal_cpow (Nat.cast_nonneg a), Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.cpow_neg, one_div]

/-- The unrestricted original real lattice is exactly twice ζ(2r) times
the original half-normalized primitive Eisenstein series. -/
theorem real_lattice_seed_tsum_eq_two_zeta_mul_primitive (r : ℝ) (hr : 1 < r) (z : ℍ) :
    ((∑' v : Fin 2 → ℤ, seed r z v : ℝ) : ℂ) =
      (2 * riemannZeta (2 * (r : ℂ))) * primitiveComplexEisenstein (r : ℂ) z := by
  rw [real_lattice_seed_tsum_gcd r hr z, Complex.ofReal_mul, real_content_sum_eq_zeta r hr,
    primitiveComplexEisenstein, Complex.ofReal_tsum]
  simp_rw [complexSeed_ofReal]
  ring

end
end ImbalancedChen.Part3.PrincipalRealLatticeGcd20261202
