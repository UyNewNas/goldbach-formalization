import ImbalancedChen.Part3ActualNativeCuspRowClasses
import ImbalancedChen.Part3Gamma0GeneralCuspWidth
import Mathlib.Data.Finset.Card

/-! The source and observing frame in the native scattering row are the
integral matrices of T08. The congruence subgroup acts between those frames. -/
namespace ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027

noncomputable section
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularGroup
open ActualCharacterCuspExpansion20261110
open Gamma0GeneralCuspWidth20261025a Gamma0ParabolicBottomRow20261025a
open NativeAllCuspEisenstein20261026b
open PrimitiveEisensteinParameterAnalytic PrimitiveRealEisensteinAutomorphy

/-- Actual oriented row in the source and observing frames. -/
def framedRow (N : ℕ) (g h : SL(2, ℤ)) (c d : ℤ) : Prop :=
  ∃ γ : CongruenceSubgroup.Gamma0 N, bottomRow (g⁻¹ * (γ : SL(2, ℤ)) * h) = ![c, d]

/-- The row selection commutes with the native primitive-pair action. -/
theorem framedRow_primitive_action_iff (N : ℕ) (g h : SL(2, ℤ)) (v : PrimitivePair) :
    framedRow N g h ((primitivePairEquiv h v).val 0) ((primitivePairEquiv h v).val 1) ↔
      allowedRow N g v := by
  have hvec : ![(primitivePairEquiv h v).val 0, (primitivePairEquiv h v).val 1] =
      (primitivePairEquiv h v).val := by
    funext j
    fin_cases j <;> rfl
  change (∃ γ : CongruenceSubgroup.Gamma0 N,
    bottomRow (g⁻¹ * (γ : SL(2, ℤ)) * h) =
      ![(primitivePairEquiv h v).val 0, (primitivePairEquiv h v).val 1]) ↔ allowedRow N g v
  rw [hvec]
  constructor
  · rintro ⟨γ, hγ⟩
    have he : primitivePairEquiv h (matrixRow (g⁻¹ * (γ : SL(2, ℤ)))) = primitivePairEquiv h v := by
      rw [← matrixRow_mul]
      exact Subtype.ext hγ
    exact ⟨γ, congrArg Subtype.val ((primitivePairEquiv h).injective he)⟩
  · rintro ⟨γ, hγ⟩
    have he : matrixRow (g⁻¹ * (γ : SL(2, ℤ))) = v := Subtype.ext hγ
    have hacted : matrixRow (g⁻¹ * (γ : SL(2, ℤ)) * h) = primitivePairEquiv h v := by
      rw [matrixRow_mul, he]
    exact ⟨γ, congrArg Subtype.val hacted⟩

/-- The actual determinant-one witness certifies the coprimality. -/
theorem framedRow_bezout (N : ℕ) (g h : SL(2, ℤ)) (c d : ℤ)
    (hr : framedRow N g h c d) : IsCoprime c d := by
  obtain ⟨γ, hγ⟩ := hr
  have hcop := bottomRow_bezout (g⁻¹ * (γ : SL(2, ℤ)) * h)
  rwa [hγ] at hcop

/-- Precisely the two signed unit possibilities can occur over zero. -/
theorem framedRow_zero_unit (N : ℕ) (g h : SL(2, ℤ)) (d : ℤ)
    (hr : framedRow N g h 0 d) : d = 1 ∨ d = -1 := by
  simpa only [isCoprime_zero_left, Int.isUnit_iff] using framedRow_bezout N g h 0 d hr

private theorem bottomRow_mul_translation (A : SL(2, ℤ)) (k c d : ℤ)
    (hrow : bottomRow A = ![c, d]) : bottomRow (A * ModularGroup.T ^ k) = ![c, d + c * k] := by
  have hc : A 1 0 = c := congrFun hrow 0
  have hd : A 1 1 = d := congrFun hrow 1
  funext i
  fin_cases i
  · change (A * ModularGroup.T ^ k) 1 0 = c
    rw [coe_mul, ModularGroup.coe_T_zpow, (Matrix.two_mul_expl _ _).2.2.1]
    simp [hc]
  · change (A * ModularGroup.T ^ k) 1 1 = d + c * k
    rw [coe_mul, ModularGroup.coe_T_zpow, (Matrix.two_mul_expl _ _).2.2.2]
    simp [hc, hd, add_comm]

private theorem framedRow_translate (N : ℕ) (hN : 0 < N) (g h : SL(2, ℤ)) (c d k : ℤ)
    (hr : framedRow N g h c d) :
    framedRow N g h c (d + c * (cuspWidth N h : ℤ) * k) := by
  obtain ⟨γ, hγ⟩ := hr
  let e : CongruenceSubgroup.Gamma0 N :=
    ⟨h * ModularGroup.T ^ ((cuspWidth N h : ℤ) * k) * h⁻¹, width_multiple_mem_gamma0 N hN h k⟩
  refine ⟨γ * e, ?_⟩
  change bottomRow (g⁻¹ * ((γ : SL(2, ℤ)) *
    (h * ModularGroup.T ^ ((cuspWidth N h : ℤ) * k) * h⁻¹)) * h) = _
  have hm : g⁻¹ * ((γ : SL(2, ℤ)) * (h * ModularGroup.T ^ ((cuspWidth N h : ℤ) * k) * h⁻¹)) * h =
      (g⁻¹ * (γ : SL(2, ℤ)) * h) * ModularGroup.T ^ ((cuspWidth N h : ℤ) * k) := by
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [hm]
  simpa only [mul_assoc] using
    bottomRow_mul_translation (g⁻¹ * (γ : SL(2, ℤ)) * h) ((cuspWidth N h : ℤ) * k) c d hγ

/-- Translation by the actual observing width gives the true row period. -/
theorem framedRow_shift_iff (N : ℕ) (hN : 0 < N) (g h : SL(2, ℤ)) (c d k : ℤ) :
    framedRow N g h c (d + c * (cuspWidth N h : ℤ) * k) ↔ framedRow N g h c d := by
  constructor
  · intro hr
    have hback := framedRow_translate N hN g h c _ (-k) hr
    have he : d + c * (cuspWidth N h : ℤ) * k + c * (cuspWidth N h : ℤ) * (-k) = d := by ring
    rwa [he] at hback
  · exact framedRow_translate N hN g h c d k

/-- The physical residues have their original observing-width modulus. -/
def residueBlock (N : ℕ) (g h : SL(2, ℤ)) (c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (c * cuspWidth N h)).filter (fun d => framedRow N g h (c : ℤ) (d : ℤ))

theorem mem_residueBlock (N : ℕ) (g h : SL(2, ℤ)) (c d : ℕ) :
    d ∈ residueBlock N g h c ↔ d < c * cuspWidth N h ∧ framedRow N g h (c : ℤ) (d : ℤ) := by
  classical
  simp [residueBlock]

theorem residueBlock_card_le (N : ℕ) (g h : SL(2, ℤ)) (c : ℕ) :
    (residueBlock N g h c).card ≤ c * cuspWidth N h := by
  classical
  unfold residueBlock
  simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range (c * cuspWidth N h))
    (fun d => framedRow N g h (c : ℤ) (d : ℤ))

end
end ImbalancedChen.Part3.NativeCuspScatteringRowArithmetic20261027
