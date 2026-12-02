import ImbalancedChen.Part3ActualOrdinaryCriticalReflection
import ImbalancedChen.Part3ActualCriticalScatteringRows
import ImbalancedChen.Part3ActualContinuedForwardDilation
import ImbalancedChen.Part3ActualYoungCramerExpansion
import ImbalancedChen.Part3ActualYoungFormalClass
import ImbalancedChen.Part3ActualYoungChannelSlot

/-! The actual forward character expansion at the continued parameters
and equality of the two reflected native spans. Every column comes from
the actual physical functions at the original level. -/
namespace ImbalancedChen.Part3.ActualReflectedCuspSpans20261110

noncomputable section
open Set Filter Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCharacterScatteringReflection20261110 ActualCriticalScatteringReciprocity20261110
open ActualCriticalCuspEvaluation20261110 ActualCharacterCuspExpansion20261110
open ActualYoungCriticalCusps20261110 ActualYoungCriticalD20261110 ActualYoungFormalClass20261110
open ActualCuspDenominatorClasses20261110
open ActualYoungCriticalProjection20261110 ActualYoungDilationInverse20261110
open ActualCharacterCuspRowReduction20261110 OriginalCharacterPairDilation20261102s
open Gamma0DegeneracyMapSourceOnly

local instance (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩

private theorem finite_sum_mem {ι : Type*} [Fintype ι] (S : Submodule ℂ (ℍ → ℂ))
    (F : ι → ℍ → ℂ) (c : ι → ℂ) {H : ℍ → ℂ}
    (he : ∀ z, H z = ∑ i, c i*F i z) (hf : ∀ i, F i ∈ S) : H ∈ S := by
  have he' : H = ∑ i, c i • F i := funext (fun z => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he z)
  rw [he']
  exact S.sum_mem (fun i _ => S.smul_mem (c i) (hf i))

/-- At nonzero critical height each actual native cusp column at t is a
finite combination of the native columns at -t. The existence is proved
using both original changes and physical primitive reflection. -/
theorem reflected_columns (N : ℕ) [NeZero N] (t : ℝ) (ht : t ≠ 0) (a : CuspRowClass N) :
    ∃ u : CuspRowClass N → ℂ, ∀ z : ℍ,
      nativeColumn N t a z = ∑ b : CuspRowClass N, u b*nativeColumn N (-t) b z := by
  classical
  let S := Submodule.span ℂ (Set.range (nativeColumn N (-t)))
  have hsr : 1/2 ≤ (criticalPoint (-t)).re := by norm_num [criticalPoint,Complex.mul_re]
  have hs1 : criticalPoint (-t) ≠ 1 := by
    intro e
    have H := congrArg Complex.re e
    norm_num [criticalPoint,Complex.mul_re] at H
  have HD {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
      (B : ℕ+) (hlevel : q^2*(B : ℕ) ∣ N) :
      (fun z : ℍ => ordinary χ (criticalPoint t) (degeneracyDiagonal B B.pos • z)) ∈ S := by
    let r := ordinaryScale χ (criticalPoint t)/ordinaryScale χ⁻¹ (criticalPoint (-t))
    apply finite_sum_mem S (nativeColumn N (-t)) (fun b => r*
      cuspCoefficient (NeZero.pos q) χ⁻¹ B N (classFrame b) (criticalPoint (-t)))
    · intro z
      rw [ordinary_critical_reflection χ hχ ht,
        continued_forward_dilation χ⁻¹ (inverse_primitive χ hχ) B N hlevel _ hsr hs1,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [r,nativeColumn]
      ring
    · intro b
      exact Submodule.subset_span ⟨b,rfl⟩
  have HC (i : CharacterSlots N) : channelFunction i.1 i.2 (criticalPoint t) ∈ S := by
    obtain ⟨f, ξ⟩ := i
    let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    obtain ⟨L, hL, j, hlevel, _, hslot⟩ := channel_slot f ξ
    apply finite_sum_mem S
      (fun b : Div L => dilationFunction ξ.primitiveCharacter hL b (criticalPoint t))
      (fun b => dilationCoefficient ξ.primitiveCharacter (criticalPoint t) j b)
    · intro z
      exact (hslot (criticalPoint t) z).trans
        (D_as_dilations ξ.primitiveCharacter hL j (criticalPoint t) z)
    · intro b
      have hb : ξ.conductor^2 * (dilation hL b : ℕ) ∣ N :=
        (level_at_dilation b).trans (dvd_of_eq hlevel)
      exact HD ξ.primitiveCharacter ξ.primitiveCharacter_isPrimitive (dilation hL b) hb
  have hcol : nativeColumn N t a ∈ S := by
    change parameterFamily ((youngCuspEquiv N).symm (nativeCuspEquiv N a)) (criticalPoint t) ∈ S
    generalize (youngCuspEquiv N).symm (nativeCuspEquiv N a) = p
    rcases p with ⟨f,u⟩
    apply finite_sum_mem S (fun ξ : DirichletCharacter ℂ (band N f.1) => channelFunction f ξ (criticalPoint t))
      (fun ξ => ((band N f.1).totient : ℂ)⁻¹*star (ξ (-(u : ZMod (band N f.1)))))
    · intro z
      rw [inverse_cusp,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      ring
    · intro ξ
      exact HC ⟨f,ξ⟩
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hcol
  exact ⟨u,fun z => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hu z).symm⟩

end
end ImbalancedChen.Part3.ActualReflectedCuspSpans20261110
