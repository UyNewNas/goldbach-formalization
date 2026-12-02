import ImbalancedChen.Part3ActualLogHeightTests
import ImbalancedChen.Part3ActualB15HorocycleSupport
import ImbalancedChen.Part3NormalizedCuspHighTailMeasure
import Batteries.Tactic.OpenPrivate

/-! The original physical log horocycle mean is zero above a finite
height for every compactly supported quotient representative. -/
namespace ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane
open Gamma0QuotientCellPushforward20261025a
open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0ParabolicBottomRow20261025a ActualCompactBruhatKernel20261025a
open NormalizedCuspCompactQuotientLp20261026b NormalizedCuspCompactFourierFubini20261026b
open ActualLogHorocycleAdjoint20261112
open private widthDiagonal_im integral_im_mul_le_one from ImbalancedChen.Part3NormalizedCuspHighTailMeasure

private theorem high_outside (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {K : Set ℍ} (hK : IsCompact K) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℍ, Y < z.im →
      orbitProjection N (frameAction N (NeZero.pos N) g z) ∉ orbitProjection N '' K := by
  rcases K.eq_empty_or_nonempty with e|ne
  · exact ⟨1,zero_lt_one,by simp [e]⟩
  obtain ⟨lo,hlo,L⟩ := hK.exists_isMinOn ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨hi,hhi,H⟩ := hK.exists_isMaxOn ne UpperHalfPlane.continuous_im.continuousOn
  let w := cuspWidth N g
  have hw := cuspWidth_pos N (NeZero.pos N) g
  have hwr : 0 < (w : ℝ) := by exact_mod_cast hw
  let Y := max hi.im lo.im⁻¹/(w : ℝ)
  refine ⟨Y,div_pos (lt_of_lt_of_le hi.im_pos (le_max_left _ _)) hwr,?_⟩
  intro z hz he
  obtain ⟨v,hv,e⟩ := he
  obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact e :
    MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) ℍ v (frameAction N (NeZero.pos N) g z))
  let u := widthDiagonal w hw • z
  let A := (γ : SL(2,ℤ))*g
  have av : A • u=v := by
    rw [← hγ]
    change ((γ : SL(2,ℤ))*g) • (widthDiagonal w hw • z) =
      (γ : SL(2,ℤ)) • ((integralReal g*widthDiagonal w hw) • z)
    rw [mul_smul,mul_smul,integralReal_smul]
  have imU : u.im = (w : ℝ)*z.im := widthDiagonal_im w hw z
  have Z : max hi.im lo.im⁻¹ < u.im := by
    rw [imU,mul_comm]
    exact (div_lt_iff₀ hwr).mp hz
  by_cases a : A 1 0=0
  · have I : v.im = u.im := by
      obtain ⟨k, h | h⟩ := (lowerLeft_zero_iff_signed_translation A).mp a
      · rw [← av, h, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
      · rw [← av, h, ModularGroup.SL_neg_smul, UpperHalfPlane.modular_T_zpow_smul,
          UpperHalfPlane.vadd_im]
    have T := (le_max_left hi.im lo.im⁻¹).trans_lt Z
    rw [← I] at T
    exact (not_lt_of_ge (isMaxOn_iff.mp H v hv)) T
  · have J := integral_im_mul_le_one A a u
    rw [av] at J
    have C := (inv_lt_iff_one_lt_mul₀ lo.im_pos).mp ((le_max_right _ _).trans_lt Z)
    nlinarith only [J,C,mul_le_mul_of_nonneg_right (isMinOn_iff.mp L v hv) u.im_pos.le]

theorem compact_logMean_cutoff (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {V : Gamma0OrbitSpace N → ℂ}
    (hV : supportedInQuotientCompact N V) :
    ∃ A : ℝ, ∀ u : ℝ, A < u → logMean N g V u = 0 := by
  obtain ⟨K,hK,hs⟩ := hV
  obtain ⟨Y,hY,H⟩ := high_outside N g hK
  refine ⟨Real.log Y,?_⟩
  intro u hu
  have e : Y < Real.exp u := (Real.log_lt_iff_lt_exp hY).mp hu
  rw [logMean,frameFourier_positive_height _ _ _ _ _ (Real.exp_pos _)]
  have Z (x : ℝ) : V (orbitProjection N (normalizedScaling N (NeZero.pos N) g •
      horizontalPoint (Real.exp u) (Real.exp_pos u) x)) = 0 := by
    by_contra h
    exact H (horizontalPoint (Real.exp u) (Real.exp_pos u) x) e (hs h)
  simp only [Z,mul_zero,integral_zero]

end
end ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112
