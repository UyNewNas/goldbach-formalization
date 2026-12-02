import ImbalancedChen.Part3NativeAllCuspInitialQuotient

/-! Changing the integral frame of the same normalized cusp preserves the
actual allowed rows and the exact width in the original Eisenstein series. -/
namespace ImbalancedChen.Part3.NativeAllCuspFrameCovariance20261026b

noncomputable section
open Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open Gamma0GeneralCuspWidth20261025a Gamma0ParabolicBottomRow20261025a
open NativeAllCuspEisenstein20261026b
open PrimitiveRealEisensteinAutomorphy PrimitiveEisensteinParameterAnalytic

private theorem width_left_le (N : ℕ) (hN : 0 < N) (γ : CongruenceSubgroup.Gamma0 N)
    (g : SL(2, ℤ)) : cuspWidth N ((γ : SL(2, ℤ)) * g) ≤ cuspWidth N g := by
  apply cuspWidth_minimal N hN _ _ (cuspWidth_pos N hN g)
  have h := width_multiple_mem_gamma0 N hN g 1
  simp only [mul_one] at h
  have hc := (CongruenceSubgroup.Gamma0 N).mul_mem
    ((CongruenceSubgroup.Gamma0 N).mul_mem γ.property h)
    ((CongruenceSubgroup.Gamma0 N).inv_mem γ.property)
  simpa only [_root_.mul_inv_rev, mul_assoc] using hc

private theorem width_left (N : ℕ) (hN : 0 < N) (γ : CongruenceSubgroup.Gamma0 N)
    (g : SL(2, ℤ)) : cuspWidth N ((γ : SL(2, ℤ)) * g) = cuspWidth N g := by
  refine le_antisymm (width_left_le N hN γ g) ?_
  simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using
    width_left_le N hN γ⁻¹ ((γ : SL(2, ℤ)) * g)

private theorem width_right (N : ℕ) (g : SL(2, ℤ)) (k : ℤ) :
    cuspWidth N (g * ModularGroup.T ^ k) = cuspWidth N g := by
  have hc : (g * ModularGroup.T ^ k) 1 0 = g 1 0 := by
    rw [coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply]
    simp [Fin.sum_univ_two]
  unfold cuspWidth
  rw [hc]

private theorem allowed_left (N : ℕ) (γ : CongruenceSubgroup.Gamma0 N)
    (g : SL(2, ℤ)) (v : PrimitivePair) :
    allowedRow N ((γ : SL(2, ℤ)) * g) v ↔ allowedRow N g v := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨γ⁻¹ * δ, ?_⟩
    simpa only [_root_.mul_inv_rev, Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc] using hδ
  · rintro ⟨δ, hδ⟩
    refine ⟨γ * δ, ?_⟩
    simpa only [_root_.mul_inv_rev, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left] using hδ

private theorem allowed_right (N : ℕ) (g : SL(2, ℤ)) (k : ℤ) (v : PrimitivePair) :
    allowedRow N (g * ModularGroup.T ^ k) v ↔ allowedRow N g v := by
  unfold allowedRow
  simp only [_root_.mul_inv_rev, ← _root_.zpow_neg, mul_assoc, bottomRow_left_translation]

private theorem original_series_congr (N : ℕ) (g h : SL(2, ℤ)) (s : ℂ) (z : ℍ)
    (hw : cuspWidth N g = cuspWidth N h)
    (hr : ∀ v : PrimitivePair, allowedRow N g v ↔ allowedRow N h v) :
    cuspEisenstein N g s z = cuspEisenstein N h s z := by
  let E : AllowedPair N g ≃ AllowedPair N h := (Equiv.refl PrimitivePair).subtypeEquiv hr
  unfold cuspEisenstein widthFactor
  rw [hw]
  exact congrArg (fun A : ℂ => (1 / 2 : ℂ) * Complex.exp (-s * (Real.log (cuspWidth N h : ℝ) : ℂ)) * A)
    (E.tsum_eq (fun v => complexSeed z v.1 s))

/-- Changing the integral representative on the left by Γ₀ keeps the same
width-normalized primitive-row series. -/
theorem cuspEisenstein_frame_left_Gamma0 (N : ℕ) (hN : 0 < N)
    (γ : CongruenceSubgroup.Gamma0 N) (g : SL(2, ℤ)) (s : ℂ) (_hs : 1 < s.re) (z : ℍ) :
    cuspEisenstein N ((γ : SL(2, ℤ)) * g) s z = cuspEisenstein N g s z :=
  original_series_congr N _ g s z (width_left N hN γ g) (allowed_left N γ g)

/-- Changing the integral representative on the right by a translation
keeps both the physical width and every actual bottom row. -/
theorem cuspEisenstein_frame_right_translation (N : ℕ) (_hN : 0 < N)
    (g : SL(2, ℤ)) (k : ℤ) (s : ℂ) (_hs : 1 < s.re) (z : ℍ) :
    cuspEisenstein N (g * ModularGroup.T ^ k) s z = cuspEisenstein N g s z :=
  original_series_congr N _ g s z (width_right N g k) (allowed_right N g k)

end
end ImbalancedChen.Part3.NativeAllCuspFrameCovariance20261026b
