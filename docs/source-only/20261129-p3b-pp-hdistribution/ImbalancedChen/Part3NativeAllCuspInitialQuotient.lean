import ImbalancedChen.Part3NativeAllCuspInitialMajorant
import ImbalancedChen.Part3Gamma0QuotientCellPushforward

/-! On the actual Γ₀ quotient the original initial cusp series is the
same width-normalized row sum, with its actual real-axis majorant. -/

namespace ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b

noncomputable section
open Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open Gamma0GeneralCuspUnitPeriod20261025a Gamma0ParabolicBottomRow20261025a
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspWidth20261025a
open PrimitiveRealEisensteinAutomorphy PrimitiveEisensteinParameterAnalytic
open PrimitiveEisensteinParameterAutomorphy NativeCuspCompactMellinSynthesis20261027

private theorem bottomRow_mul_right (a b : SL(2, ℤ)) :
    bottomRow (a * b) = bottomRow a ᵥ* (b : Matrix (Fin 2) (Fin 2) ℤ) := rfl

private theorem allowedRow_right (N : ℕ) (g : SL(2, ℤ)) (γ : CongruenceSubgroup.Gamma0 N)
    (v : PrimitivePair) :
    allowedRow N g v ↔ allowedRow N g (primitivePairEquiv (γ : SL(2, ℤ)) v) := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ * γ, ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, bottomRow_mul_right, hδ, primitivePairEquiv_value]
  · rintro ⟨δ, hδ⟩
    refine ⟨δ * γ⁻¹, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, bottomRow_mul_right, hδ,
      primitivePairEquiv_value, Matrix.vecMul_vecMul, ← coe_mul, mul_inv_cancel, coe_one,
      Matrix.vecMul_one]

private def allowedPairEquiv (N : ℕ) (g : SL(2, ℤ)) (γ : CongruenceSubgroup.Gamma0 N) :
    AllowedPair N g ≃ AllowedPair N g :=
  (primitivePairEquiv (γ : SL(2, ℤ))).subtypeEquiv (allowedRow_right N g γ)

/-- Actual Γ₀ invariance is reindexing of the same allowed rows, with
normalized upper-half-plane heights tracked before summing. -/
theorem cuspEisenstein_gamma0_invariant (N : ℕ) (_hN : 0 < N) (g : SL(2, ℤ))
    (γ : CongruenceSubgroup.Gamma0 N) (s : ℂ) (z : ℍ) :
    cuspEisenstein N g s ((γ : SL(2, ℤ)) • z) = cuspEisenstein N g s z := by
  let E := allowedPairEquiv N g γ
  simp only [cuspEisenstein]
  apply congrArg (fun B : ℂ => (1 / 2 : ℂ) * widthFactor N g s * B)
  calc
    _ = ∑' v : AllowedPair N g, complexSeed z (E v).1 s :=
      tsum_congr (fun v => complexSeed_SL2_apply s (γ : SL(2, ℤ)) z v.1)
    _ = _ := E.tsum_eq (fun v => complexSeed z v.1 s)

def initialQuotient (N : ℕ) [NeZero N] (g : SL(2, ℤ)) (s : ℂ) : Gamma0OrbitSpace N → ℂ :=
  Quotient.lift (cuspEisenstein N g s) (by
    intro z w h
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp h
    rw [← hγ]
    exact cuspEisenstein_gamma0_invariant N (NeZero.pos N) g γ s w)

@[simp] theorem initialQuotient_projection (N : ℕ) [NeZero N] (g : SL(2, ℤ)) (s : ℂ) (z : ℍ) :
    initialQuotient N g s (orbitProjection N z) = cuspEisenstein N g s z := rfl

theorem initialQuotient_vertical_le (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    (σ : ℝ) (hσ : 1 < σ) (t : ℝ) (u : Gamma0OrbitSpace N) :
    ‖initialQuotient N g (verticalParameter σ t) u‖ ≤ (initialQuotient N g (σ : ℂ) u).re := by
  induction u using Quotient.inductionOn with
  | _ z => exact norm_cuspEisenstein_vertical_le N (NeZero.pos N) g σ hσ t z

end
end ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b
