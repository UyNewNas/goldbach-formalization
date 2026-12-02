import ImbalancedChen.Part3ActualParabolicNonzeroRows

/-! The actual positive-denominator Fourier term in the unit-width
normalization, with its original residue and signed frequency. -/
namespace ImbalancedChen.Part3.ActualNormalizedGeometricFourier20261202

noncomputable section
open Complex Matrix
open scoped MatrixGroups BigOperators
open ActualParabolicNonzeroRows20261123 ActualParabolicScatteringRows20261110
open NativeCuspScatteringRowArithmetic20261027 NativeCuspScatteringDirichlet20261027
open Gamma0GeneralCuspWidth20261025a PowerSeedFourierLaplaceFubini

/-- A normalized lower row multiplies its two integer entries by the
width factors of the physical source and observing frames. -/
theorem geometricTerm_normalized (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (n : ℤ) (c : ℕ+) :
    let C : ℝ := (c : ℝ) * Real.sqrt ((cuspWidth N g : ℝ) * (cuspWidth N h : ℝ))
    let D (d : ℕ) : ℝ := (d : ℝ) * Real.sqrt (cuspWidth N g : ℝ) / Real.sqrt (cuspWidth N h : ℝ)
    geometricTerm N g h s n c = (C : ℂ) ^ (-(2*s)) *
      ∑ d ∈ residueBlock N g h c, Complex.exp (2 * (Real.pi : ℂ) * (n : ℂ) * I * ((D d/C : ℝ) : ℂ)) := by
  dsimp only
  have hg : 0 < (cuspWidth N g : ℝ) := by exact_mod_cast cuspWidth_pos N hN g
  have hh : 0 < (cuspWidth N h : ℝ) := by exact_mod_cast cuspWidth_pos N hN h
  have hc : 0 < (c : ℝ) := by exact_mod_cast c.pos
  have hC := mul_pos hc (Real.sqrt_pos.2 (mul_pos hg hh))
  have weight :
      denominatorWeight N g h c s =
        (((c : ℝ) * Real.sqrt ((cuspWidth N g : ℝ) * (cuspWidth N h : ℝ)) : ℝ) : ℂ) ^ (-(2*s)) := by
    unfold denominatorWeight scatteringWidthFactor
    rw [show ((c : ℕ) : ℂ) = ((c : ℝ) : ℂ) by norm_cast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne'),
      ← Complex.ofReal_log hc.le, ← Complex.ofReal_log hC.le,
      Real.log_mul hc.ne' (Real.sqrt_pos.2 (mul_pos hg hh)).ne',
      Real.log_sqrt (mul_pos hg hh).le, Real.log_mul hg.ne' hh.ne', ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have ratio (d : ℕ) :
      residueShift N h c d = (d : ℝ) * Real.sqrt (cuspWidth N g : ℝ) / Real.sqrt (cuspWidth N h : ℝ) /
        ((c : ℝ) * Real.sqrt ((cuspWidth N g : ℝ) * (cuspWidth N h : ℝ))) := by
    rw [residueShift, Real.sqrt_mul hg.le]
    field_simp [hc.ne', hh.ne', (Real.sqrt_pos.2 hg).ne', (Real.sqrt_pos.2 hh).ne']
    linear_combination (d : ℝ) * (Real.sq_sqrt hh.le)
  rw [geometricTerm, weight]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [← ratio, fourierPhase, Int.cast_neg]
  congr 1
  ring

end
end ImbalancedChen.Part3.ActualNormalizedGeometricFourier20261202
