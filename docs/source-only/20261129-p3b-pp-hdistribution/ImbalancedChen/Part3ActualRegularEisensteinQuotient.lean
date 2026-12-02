import ImbalancedChen.Part3ActualNativeHorocycleParameter
import ImbalancedChen.Part3ActualContinuousNativeQuotient

/-! The continued unit-leading cusp functions on the physical quotient, at
all regular points between the initial and critical Mellin contours.
Compact zero-mode tests below use the actual quotient measurable structure. -/
namespace ImbalancedChen.Part3.ActualRegularEisensteinQuotient20261110

noncomputable section
open Set Filter Topology MeasureTheory Complex UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators Classical
open ActualCharacterCuspExpansion20261110 ActualCharacterCriticalFamily20261110
open ActualYoungCriticalD20261110 ActualYoungCriticalCusps20261110 ActualCriticalCuspEvaluation20261110
open ActualYoungDilationInverse20261110 ActualCuspDenominatorClasses20261110
open ActualContinuousSpatialProfiles20261110 ActualPrincipalOldformRemoval20261102r
open Gamma0DegeneracyMapSourceOnly CompletedActualEisensteinIdentity20261025a
open FiniteLevelEisensteinOldforms20261025a Gamma0QuotientCellPushforward20261025a
open private D_spatial from ImbalancedChen.Part3ActualNativeHorocycleParameter
open private slot band_pos fromBand from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private Slot.pos Slot.j Slot.level from ImbalancedChen.Part3ActualNativeSpatialContinuity

private theorem dilation_invariant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (N : ℕ) [NeZero N] (d : ℕ+) (hd : q^2*(d : ℕ) ∣ N)
    (s : ℂ) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) (γ : CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    ordinary χ s (degeneracyDiagonal d d.pos • (γ • z)) =
      ordinary χ s (degeneracyDiagonal d d.pos • z) := by
  by_cases hq : q = 1
  · subst q
    have hlevel : (d : ℕ) ∣ N := by simpa only [one_pow, one_mul] using hd
    have H := principal_dilation_Gamma0_invariant_of_initial_real principalInitialRealRay
      N (NeZero.pos N) d hlevel s hs₀ hs₁ γ.val γ.property z
    rw [pnatDilate_eq_degeneracy, pnatDilate_eq_degeneracy] at H
    simp only [ordinary, principalOrdinary]
    exact congrArg (fun value : ℂ => ((Real.pi : ℂ)^s / Complex.Gamma s *
      reciprocalL (1 : DirichletCharacter ℂ 1) (2*s)) * value) H
  · have H := completed_oldform_invariant (NeZero.pos q) hq χ hχ N d hd γ.val γ.property z s
    simp only [ordinary, if_neg hq, primitiveFamily]
    exact congrArg (fun value : ℂ => uncompletionFactor χ s * value) H

private theorem D_invariant {q L N : ℕ} [NeZero q] [NeZero N]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hL : 0 < L) (j : Div L) (hlevel : q^2*L ∣ N)
    (s : ℂ) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) (γ : CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    criticalD χ hL j s (γ • z) = criticalD χ hL j s z := by
  have hV : (fun b : Div L => ordinary χ s
        (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • (γ • z))) =
      (fun b : Div L => ordinary χ s
        (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)) := by
    funext b
    exact dilation_invariant χ hχ N (dilation hL b)
      ((level_at_dilation b).trans hlevel) s hs₀ hs₁ γ z
  unfold criticalD
  rw [hV]

private theorem fromBand_props {N : ℕ} [NeZero N] (f : Div N)
    (ξ : DirichletCharacter ℂ (band N f.1)) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    Continuous (fromBand f ξ s) ∧ ∀ (γ : CongruenceSubgroup.Gamma0 N) (z : ℍ),
      fromBand f ξ s (γ • z) = fromBand f ξ s z := by
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  let S := slot (NeZero.pos ξ.conductor) f ξ.conductor_dvd_level
  exact ⟨D_spatial ξ.primitiveCharacter (Slot.pos S) (Slot.j S) s,
    D_invariant ξ.primitiveCharacter ξ.primitiveCharacter_isPrimitive
      (Slot.pos S) (Slot.j S) (dvd_of_eq (Slot.level S)) s h₀ h₁⟩

theorem native_regular_profile {N : ℕ} [NeZero N] (a : NativeCusps N) (s : ℂ)
    (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    Continuous (cuspFamily N a s) ∧ ∀ (γ : CongruenceSubgroup.Gamma0 N) (z : ℍ),
      cuspFamily N a s (γ • z) = cuspFamily N a s z := by
  classical
  change Continuous (parameterFamily ((youngCuspEquiv N).symm a) s) ∧
    ∀ (γ : CongruenceSubgroup.Gamma0 N) (z : ℍ),
      parameterFamily ((youngCuspEquiv N).symm a) s (γ • z) =
        parameterFamily ((youngCuspEquiv N).symm a) s z
  generalize (youngCuspEquiv N).symm a = p
  rcases p with ⟨f,u⟩
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let c : DirichletCharacter ℂ (band N f.1) → ℂ := fun ξ => ξ ((-(u : ZMod (band N f.1)))⁻¹)
  have hexp : parameterFamily (⟨f,u⟩ : Parameters N) s = fun z =>
      ((band N f.1).totient : ℂ)⁻¹ *
        ∑ ξ : DirichletCharacter ℂ (band N f.1), c ξ * fromBand f ξ s z := rfl
  rw [hexp]
  constructor
  · exact continuous_const.mul (continuous_finsetSum _ (fun ξ _ =>
      (fromBand_props f ξ s h₀ h₁).1.const_mul _))
  · intro γ z
    refine congrArg (fun value : ℂ => ((band N f.1).totient : ℂ)⁻¹ * value) ?_
    apply Finset.sum_congr rfl
    intro ξ _
    rw [(fromBand_props f ξ s h₀ h₁).2 γ z]

def descended {N : ℕ} [NeZero N] (a : NativeCusps N) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    Gamma0OrbitSpace N → ℂ :=
  Quotient.lift (cuspFamily N a s) (by
    intro z w h
    obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp h
    rw [← hγ]
    exact (native_regular_profile a s h₀ h₁).2 γ w)

@[simp] theorem descended_projection {N : ℕ} [NeZero N] (a : NativeCusps N)
    (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) (z : ℍ) :
    descended a s h₀ h₁ (orbitProjection N z) = cuspFamily N a s z := rfl

theorem descended_continuous_measurable {N : ℕ} [NeZero N] (a : NativeCusps N)
    (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    Continuous (descended a s h₀ h₁) ∧ Measurable (descended a s h₀ h₁) :=
  ⟨(native_regular_profile a s h₀ h₁).1.quotient_lift _,
    measurable_from_quotient.mpr (native_regular_profile a s h₀ h₁).1.measurable⟩

theorem descended_critical {N : ℕ} [NeZero N] (a : NativeCusps N) (t : ℝ)
    (h₀ : criticalPoint t ≠ 0) (h₁ : criticalPoint t ≠ 1) :
    descended a (criticalPoint t) h₀ h₁ = quotientProfile ((youngCuspEquiv N).symm a) t := by
  funext u
  exact Quotient.inductionOn u (fun _ => rfl)

end
end ImbalancedChen.Part3.ActualRegularEisensteinQuotient20261110
