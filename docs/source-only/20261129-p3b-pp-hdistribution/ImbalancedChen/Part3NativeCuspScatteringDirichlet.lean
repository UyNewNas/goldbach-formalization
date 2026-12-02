import ImbalancedChen.Part3NativeCuspScatteringRowArithmetic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.PSeries

/-! The Dirichlet series of the actual admissible denominator rows.
The two geometric widths multiply the bare counting L-series. -/
namespace ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027

noncomputable section
open Matrix
open scoped MatrixGroups
open Gamma0GeneralCuspWidth20261025a NativeCuspScatteringRowArithmetic20261027

def scatteringWidthFactor (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) : ℂ :=
  Complex.exp (-s * ((Real.log (cuspWidth N g : ℝ) + Real.log (cuspWidth N h : ℝ) : ℝ) : ℂ))

def scatteringDirichletCoeff (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) : ℕ :=
  (residueBlock N g h c).card

def scatteringCoeffComplex (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) : ℂ :=
  (scatteringDirichletCoeff N g h c : ℂ)

def scatteringDirichletTerm (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) (c : ℕ) : ℂ :=
  scatteringWidthFactor N g h s * LSeries.term (scatteringCoeffComplex N g h) (2*s) c

def scatteringDirichletSeries (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) : ℂ :=
  scatteringWidthFactor N g h s * LSeries (scatteringCoeffComplex N g h) (2*s)

theorem scatteringDirichletSeries_eq_tsum (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) :
    scatteringDirichletSeries N g h s = ∑' c : ℕ, scatteringDirichletTerm N g h s c := by
  unfold scatteringDirichletSeries scatteringDirichletTerm LSeries
  exact tsum_mul_left.symm

@[simp] theorem scatteringDirichletCoeff_zero (N : ℕ) (g h : SL(2,ℤ)) :
    scatteringDirichletCoeff N g h 0 = 0 := by
  unfold scatteringDirichletCoeff
  exact Nat.eq_zero_of_le_zero (by simpa only [zero_mul] using residueBlock_card_le N g h 0)

theorem scatteringDirichletTerm_eq_weighted_card (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) (c : ℕ) :
    scatteringDirichletTerm N g h s c =
      (scatteringWidthFactor N g h s * (c : ℂ)^(-(2*s))) * ((residueBlock N g h c).card : ℂ) := by
  have hz : scatteringCoeffComplex N g h 0 = 0 := by simp [scatteringCoeffComplex]
  rw [scatteringDirichletTerm, LSeries.term_def₀ hz, scatteringCoeffComplex, scatteringDirichletCoeff]
  ring

theorem scatteringDirichletTerm_norm_le (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) (c : ℕ) :
    ‖scatteringDirichletTerm N g h s c‖ ≤
      (‖scatteringWidthFactor N g h s‖ * (cuspWidth N h : ℝ)) * (c : ℝ)^(1-2*s.re) := by
  by_cases hc : c = 0
  · subst c
    rw [scatteringDirichletTerm, LSeries.term_zero, mul_zero, norm_zero]
    positivity
  have hcR : 0 < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hcount : (scatteringDirichletCoeff N g h c : ℝ) ≤
      (c : ℝ) * (cuspWidth N h : ℝ) := by
    exact_mod_cast residueBlock_card_le N g h c
  have hRe : (2*s).re = 2*s.re := by simp [Complex.mul_re]
  rw [scatteringDirichletTerm, LSeries.term_of_ne_zero hc, norm_mul, norm_div,
    scatteringCoeffComplex, Complex.norm_natCast,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hc), hRe]
  calc
    _ ≤ ‖scatteringWidthFactor N g h s‖ *
        (((c : ℝ) * (cuspWidth N h : ℝ)) / (c : ℝ)^(2*s.re)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcount (Real.rpow_nonneg hcR.le _)) (norm_nonneg _)
    _ = _ := by
      rw [Real.rpow_sub hcR, Real.rpow_one]
      ring

/-- For the actual pair of cusp frames, the absolute Dirichlet terms of
the genuine finite residue counts are summable on the initial half-plane. -/
theorem scatteringDirichletTerm_norm_summable (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ)
    (hs : 1 < s.re) : Summable (fun c : ℕ => ‖scatteringDirichletTerm N g h s c‖) := by
  have hp : 1 - 2*s.re < -1 := by linarith
  exact ((Real.summable_nat_rpow.mpr hp).mul_left
    (‖scatteringWidthFactor N g h s‖ * (cuspWidth N h : ℝ))).of_nonneg_of_le
      (fun _ => norm_nonneg _) (scatteringDirichletTerm_norm_le N g h s)

end
end ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027
