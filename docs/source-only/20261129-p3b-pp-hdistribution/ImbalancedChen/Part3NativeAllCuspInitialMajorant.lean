import ImbalancedChen.Part3PrimitiveEisensteinInitialSeed
import ImbalancedChen.Part3Gamma0GeneralCuspUnitPeriod
import ImbalancedChen.Part3Gamma0ParabolicBottomRow

/-! The original all-cusp Eisenstein sum on Re(s)>1. The allowed rows
are the actual bottom rows of g^{-1} Γ₀(N), and the half factor and width
factor belong to the same normalized physical series. -/

namespace ImbalancedChen.Part3.NativeCuspCompactMellinSynthesis20261027

noncomputable def verticalParameter (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem verticalParameter_re (σ t : ℝ) : (verticalParameter σ t).re = σ := by
  simp [verticalParameter, Complex.mul_re]

end ImbalancedChen.Part3.NativeCuspCompactMellinSynthesis20261027

namespace ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b

noncomputable section
open Complex UpperHalfPlane EisensteinSeries Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0ParabolicBottomRow20261025a
open PrimitiveEisensteinParameterAnalytic RealEisensteinSeedConvergence
open NativeCuspCompactMellinSynthesis20261027

def allowedRow (N : ℕ) (g : SL(2, ℤ)) (v : PrimitivePair) : Prop :=
  ∃ γ : CongruenceSubgroup.Gamma0 N, bottomRow (g⁻¹ * (γ : SL(2, ℤ))) = v.1

abbrev AllowedPair (N : ℕ) (g : SL(2, ℤ)) := {v : PrimitivePair // allowedRow N g v}

def widthFactor (N : ℕ) (g : SL(2, ℤ)) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (cuspWidth N g : ℝ) : ℂ))

def cuspEisenstein (N : ℕ) (g : SL(2, ℤ)) (s : ℂ) (z : ℍ) : ℂ :=
  (1 / 2 : ℂ) * widthFactor N g s * ∑' v : AllowedPair N g, complexSeed z v.1 s

theorem cuspEisenstein_eq_widthFactor_mul (N : ℕ) (_hN : 0 < N)
    (g : SL(2, ℤ)) (s : ℂ) (z : ℍ) :
    cuspEisenstein N g s z =
      (1 / 2 : ℂ) * widthFactor N g s * ∑' v : AllowedPair N g, complexSeed z v.1 s := rfl

theorem nativeRow_norm_summable (N : ℕ) (g : SL(2, ℤ)) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    Summable (fun v : AllowedPair N g => ‖complexSeed z v.1 s‖) := by
  have hSub := (primitiveSeed_summable s.re hs z).subtype (allowedRow N g)
  change Summable (fun v : AllowedPair N g => seed s.re z v.1.1) at hSub
  simp_rw [norm_complexSeed, positiveBase_rpow_eq_seed]
  exact hSub

private theorem norm_widthFactor (N : ℕ) (g : SL(2, ℤ)) (s : ℂ) :
    ‖widthFactor N g s‖ = Real.exp (-s.re * Real.log (cuspWidth N g : ℝ)) := by
  rw [widthFactor, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    neg_mul]

theorem cuspEisenstein_ofReal (N : ℕ) (g : SL(2, ℤ)) (σ : ℝ) (z : ℍ) :
    cuspEisenstein N g (σ : ℂ) z = ((1 / 2 : ℝ) *
      Real.exp (-σ * Real.log (cuspWidth N g : ℝ)) *
      (∑' v : AllowedPair N g, seed σ z v.1.1) : ℝ) := by
  rw [cuspEisenstein, widthFactor]
  simp_rw [complexSeed_ofReal, ← Complex.ofReal_tsum]
  push_cast
  rfl

/-- The exact original physical real-axis majorant for the complex vertical
line, using the same cusp and the same width-normalized genuine summands. -/
theorem norm_cuspEisenstein_vertical_le (N : ℕ) (_hN : 0 < N) (g : SL(2, ℤ))
    (σ : ℝ) (hσ : 1 < σ) (t : ℝ) (z : ℍ) :
    ‖cuspEisenstein N g (verticalParameter σ t) z‖ ≤ (cuspEisenstein N g (σ : ℂ) z).re := by
  let s := verticalParameter σ t
  have hs : 1 < s.re := by simpa [s] using hσ
  have hnorm := norm_tsum_le_tsum_norm (nativeRow_norm_summable N g s hs z)
  rw [cuspEisenstein_ofReal, Complex.ofReal_re]
  change ‖cuspEisenstein N g s z‖ ≤ _
  rw [cuspEisenstein, norm_mul, norm_mul, norm_widthFactor]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, show s.re = σ from verticalParameter_re σ t]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  exact hnorm.trans_eq (tsum_congr (fun v => by
    rw [norm_complexSeed, show s.re = σ from verticalParameter_re σ t, positiveBase_rpow_eq_seed]))

private theorem widthDiagonal_inv_im (w : ℕ) (hw : 0 < w) (z : ℍ) :
    ((widthDiagonal w hw)⁻¹ • z).im = z.im / (w : ℝ) := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  change (mapGL ℝ (widthDiagonal w hw)⁻¹ • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hd : UpperHalfPlane.denom (mapGL ℝ (widthDiagonal w hw)⁻¹) z =
      (Real.sqrt (w : ℝ) : ℂ) := by
    change (((widthDiagonal w hw)⁻¹ 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((widthDiagonal w hw)⁻¹ 1 1 : ℝ) : ℂ) = _
    rw [SL2_inv_expl (widthDiagonal w hw)]
    simp [widthDiagonal]
  rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hw'.le, SpecialLinearGroup.det_mapGL]
  simp

/-- At an allowed primitive row, the literal positive lattice base divided by
the physical cusp width is the imaginary part in the actual normalized chart. -/
theorem allowedRow_height (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (γ : CongruenceSubgroup.Gamma0 N) (v : PrimitivePair)
    (hv : bottomRow (g⁻¹ * (γ : SL(2, ℤ))) = v.1) (z : ℍ) :
    ((normalizedScaling N hN g)⁻¹ • ((γ : SL(2, ℤ)) • z)).im =
      positiveBase z v / (cuspWidth N g : ℝ) := by
  have hinv : (integralReal g)⁻¹ = integralReal g⁻¹ := by
    unfold integralReal
    exact (map_inv _ _).symm
  rw [normalizedScaling, _root_.mul_inv_rev, mul_smul, hinv, integralReal_smul,
    widthDiagonal_inv_im, ← mul_smul]
  change (mapGL ℝ (g⁻¹ * (γ : SL(2, ℤ))) • z).im / (cuspWidth N g : ℝ) = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hd : UpperHalfPlane.denom (mapGL ℝ (g⁻¹ * (γ : SL(2, ℤ)))) z =
      (v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ) := by
    change (((bottomRow (g⁻¹ * (γ : SL(2, ℤ))) 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) +
      (((bottomRow (g⁻¹ * (γ : SL(2, ℤ))) 1 : ℤ) : ℝ) : ℂ) = _
    simp only [hv, Complex.ofReal_intCast]
  rw [hd, positiveBase, SpecialLinearGroup.det_mapGL]
  simp

/-- Physical normalized height of any integral lift of the original allowed row.
Its implicit representative is certified by the defining Γ₀ row condition. -/
def rowWitness {N : ℕ} {g : SL(2, ℤ)} (v : AllowedPair N g) :
    CongruenceSubgroup.Gamma0 N := Classical.choose v.2

theorem cuspEisenstein_eq_normalizedRow_sum (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (s : ℂ) (z : ℍ) :
    cuspEisenstein N g s z =
      (1 / 2 : ℂ) * ∑' v : AllowedPair N g, Complex.exp
        (s * (Real.log (((normalizedScaling N hN g)⁻¹ • ((rowWitness v : SL(2, ℤ)) • z)).im) : ℂ)) := by
  rw [cuspEisenstein, mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro v
  rw [allowedRow_height N hN g (rowWitness v) v.1 (Classical.choose_spec v.2),
    widthFactor, complexSeed, ← Complex.exp_add, Real.log_div (positiveBase_pos z v.1).ne']
  · push_cast
    congr 1
    ring
  · exact (Nat.cast_pos.mpr (cuspWidth_pos N hN g)).ne'

end
end ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b
