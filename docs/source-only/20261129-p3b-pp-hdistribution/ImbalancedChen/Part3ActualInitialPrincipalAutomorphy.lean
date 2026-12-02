import ImbalancedChen.Part3ActualIncomingSpatialContinuity
import ImbalancedChen.Part3Gamma0ActualCusps
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs

/-! The original primitive complex Eisenstein series: exact Möbius
cancellation and the actual integer oldform conjugacy on its initial domain. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups

namespace ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly
open Matrix Matrix.SpecialLinearGroup MatrixGroups
open Gamma0ActualCuspsSourceOnly

private def castSL (g : SL(2, ℤ)) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g

/-- The c-entry division is integral because Nd divides the source c-entry.
The displayed matrix is explicitly [[a,d*b],[c/d,e]]. -/
theorem exists_gamma0_degeneracy_matrix (N d : ℕ) (hN : 0 < N)
    (hd : 0 < d) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (N * d)) :
    ∃ γ' : SL(2, ℤ),
      γ' ∈ CongruenceSubgroup.Gamma0 N ∧
      γ' 0 0 = γ 0 0 ∧
      γ' 0 1 = (d : ℤ) * γ 0 1 ∧
      (d : ℤ) * γ' 1 0 = γ 1 0 ∧
      γ' 1 1 = γ 1 1 ∧
      castSL γ' =
        degeneracyDiagonal d hd * castSL γ * (degeneracyDiagonal d hd)⁻¹ := by
  have hdiv : ((N * d : ℕ) : ℤ) ∣ γ 1 0 :=
    (gamma0_mem_iff_level_dvd_c (N * d) γ).mp hγ
  obtain ⟨k, hk⟩ := hdiv
  have hc : γ 1 0 = (N : ℤ) * (d : ℤ) * k := by
    simpa only [Nat.cast_mul, mul_assoc] using hk
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0, (d : ℤ) * γ 0 1;
        (N : ℤ) * k, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      rw [hc] at hdet
      nlinarith [hdet]⟩
  have hmem : γ' ∈ CongruenceSubgroup.Gamma0 N := by
    rw [gamma0_mem_iff_level_dvd_c]
    change (N : ℤ) ∣ (N : ℤ) * k
    exact ⟨k, rfl⟩
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdr).ne'
  have hsqr : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) :=
    Real.sq_sqrt hdr.le
  let δ := degeneracyDiagonal d hd
  have hcast (g : SL(2, ℤ)) :
      (castSL g).1 = !![(g 0 0 : ℝ), (g 0 1 : ℝ); (g 1 0 : ℝ), (g 1 1 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdiag : δ.1 = !![Real.sqrt (d : ℝ), 0; 0, 1 / Real.sqrt (d : ℝ)] := rfl
  have hcomm : castSL γ' * δ = δ * castSL γ := by
    apply Subtype.val_injective
    change (castSL γ').1 * δ.1 = δ.1 * (castSL γ).1
    rw [hcast, hcast, hdiag, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · change (γ 0 0 : ℝ) * Real.sqrt (d : ℝ) + (((d : ℤ) * γ 0 1 : ℤ) : ℝ) * 0 =
          Real.sqrt (d : ℝ) * (γ 0 0 : ℝ) + 0 * (γ 1 0 : ℝ)
      ring
    · change (γ 0 0 : ℝ) * 0 + (((d : ℤ) * γ 0 1 : ℤ) : ℝ) *
          (1 / Real.sqrt (d : ℝ)) =
          Real.sqrt (d : ℝ) * (γ 0 1 : ℝ) + 0 * (γ 1 1 : ℝ)
      simp only [mul_zero, zero_add, zero_mul, add_zero, Int.cast_mul, Int.cast_natCast]
      field_simp [hs]
      linear_combination -(γ 0 1 : ℝ) * hsqr
    · change (((N : ℤ) * k : ℤ) : ℝ) * Real.sqrt (d : ℝ) + (γ 1 1 : ℝ) * 0 =
          0 * (γ 0 0 : ℝ) + (1 / Real.sqrt (d : ℝ)) * (γ 1 0 : ℝ)
      rw [hc]
      simp only [mul_zero, add_zero, zero_mul, zero_add, Int.cast_mul, Int.cast_natCast]
      field_simp [hs]
      ring_nf
      rw [hsqr]
    · change (((N : ℤ) * k : ℤ) : ℝ) * 0 + (γ 1 1 : ℝ) * (1 / Real.sqrt (d : ℝ)) =
          0 * (γ 0 1 : ℝ) + (1 / Real.sqrt (d : ℝ)) * (γ 1 1 : ℝ)
      ring
  have hreal : castSL γ' = δ * castSL γ * δ⁻¹ := by
    calc
      castSL γ' = (castSL γ' * δ) * δ⁻¹ := by group
      _ = δ * castSL γ * δ⁻¹ := by rw [hcomm]
  refine ⟨γ', hmem, ?_, ?_, ?_, ?_, hreal⟩
  · rfl
  · rfl
  · change (d : ℤ) * ((N : ℤ) * k) = γ 1 0
    rw [hc]
    ring
  · rfl

private lemma castSL_smul (g : SL(2, ℤ)) (z : ℍ) :
    castSL g • z = g • z := by
  rfl

/-- If f is actually Gamma0(N)-invariant, its scaled function f(d*z)
is Gamma0(Nd)-invariant via the explicit integral matrix above. -/
theorem scaled_function_gamma0_invariant (N d : ℕ)
    (hN : 0 < N) (hd : 0 < d) (f : ℍ → ℂ)
    (hf : ∀ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma0 N →
      ∀ z : ℍ, f (g • z) = f z) :
    ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 (N * d) →
      ∀ z : ℍ,
        f (degeneracyDiagonal d hd • (γ • z)) =
          f (degeneracyDiagonal d hd • z) := by
  intro γ hγ z
  obtain ⟨γ', hmem, _, _, _, _, hreal⟩ :=
    exists_gamma0_degeneracy_matrix N d hN hd γ hγ
  have hcomm : degeneracyDiagonal d hd * castSL γ =
      castSL γ' * degeneracyDiagonal d hd := by
    rw [hreal]
    group
  calc
    f (degeneracyDiagonal d hd • (γ • z)) =
        f ((degeneracyDiagonal d hd * castSL γ) • z) := by
      rw [← castSL_smul γ z, mul_smul]
    _ = f ((castSL γ' * degeneracyDiagonal d hd) • z) := by
      rw [hcomm]
    _ = f (γ' • (degeneracyDiagonal d hd • z)) := by
      rw [mul_smul, castSL_smul]
    _ = f (degeneracyDiagonal d hd • z) := hf γ' hmem _


end ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly

namespace ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic

abbrev PrimitivePair := EisensteinSeries.gammaSet 1 1 0

def positiveBase (z : ℍ) (v : PrimitivePair) : ℝ :=
  z.im / ‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ ^ 2

def complexSeed (z : ℍ) (v : PrimitivePair) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (positiveBase z v) : ℂ))

def primitiveComplexEisenstein (s : ℂ) (z : ℍ) : ℂ :=
  (1 / 2 : ℂ) * ∑' v : PrimitivePair, complexSeed z v s

end ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic

namespace ImbalancedChen.Part3.PrimitiveRealEisensteinAutomorphy
open Matrix

def primitivePairEquiv (γ : SL(2, ℤ)) :
    EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 :=
  (EisensteinSeries.gammaSetEquiv (N := 1) (r := 1) (0 : Fin 2 → ZMod 1) γ).trans
    (Equiv.setCongr (by rw [Matrix.zero_vecMul]))

end ImbalancedChen.Part3.PrimitiveRealEisensteinAutomorphy

namespace ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy
open Matrix EisensteinSeries
open PrimitiveRealEisensteinAutomorphy PrimitiveEisensteinParameterAnalytic
open Gamma0DegeneracyMapSourceOnly

theorem primitivePairEquiv_value (γ : SL(2, ℤ)) (v : PrimitivePair) :
    ((primitivePairEquiv γ) v).1 = v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
  rfl

private theorem linear_apply (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    (v 0 : ℂ) * ((γ • z : ℍ) : ℂ) + (v 1 : ℂ) =
      (UpperHalfPlane.denom γ z)⁻¹ *
        ((v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 * (z : ℂ) +
          (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1) := by
  simpa [EisensteinSeries.eisSummand] using (EisensteinSeries.eisSummand_SL2_apply (-1) v γ z)

theorem positiveBase_SL2_apply (γ : SL(2, ℤ)) (z : ℍ) (v : PrimitivePair) :
    positiveBase (γ • z) v = positiveBase z ((primitivePairEquiv γ) v) := by
  let D : ℂ := UpperHalfPlane.denom γ z
  let T : Fin 2 → ℤ := v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)
  have hD : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero γ z)
  have him : (γ • z).im = z.im / ‖D‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hlin : (v.1 0 : ℂ) * ((γ • z : ℍ) : ℂ) + (v.1 1 : ℂ) =
      D⁻¹ * ((T 0 : ℂ) * (z : ℂ) + (T 1 : ℂ)) := linear_apply v.1 γ z
  have hnorm : ‖(v.1 0 : ℂ) * ((γ • z : ℍ) : ℂ) + (v.1 1 : ℂ)‖ =
      ‖(T 0 : ℂ) * (z : ℂ) + (T 1 : ℂ)‖ / ‖D‖ := by
    rw [hlin, norm_mul, norm_inv, div_eq_mul_inv]
    ring
  rw [positiveBase, positiveBase, him, hnorm, div_pow, primitivePairEquiv_value]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hD) _ _

theorem complexSeed_SL2_apply (s : ℂ) (γ : SL(2, ℤ)) (z : ℍ) (v : PrimitivePair) :
    complexSeed (γ • z) v s = complexSeed z ((primitivePairEquiv γ) v) s := by
  rw [complexSeed, complexSeed, positiveBase_SL2_apply γ z v]

theorem primitiveComplexEisenstein_SL2_invariant
    (s : ℂ) (_hs : 1 < s.re) (γ : SL(2, ℤ)) (z : ℍ) :
    primitiveComplexEisenstein s (γ • z) = primitiveComplexEisenstein s z := by
  unfold primitiveComplexEisenstein
  congr 1
  exact (tsum_congr (fun v => complexSeed_SL2_apply s γ z v)).trans
    ((primitivePairEquiv γ).tsum_eq (fun v : PrimitivePair => complexSeed z v s))

/-- The actual primitive Eisenstein oldform on its initial half plane. -/
theorem primitiveComplexEisenstein_dilation_invariant (N : ℕ) (hN : 0 < N)
    (d : ℕ+) (hd : (d : ℕ) ∣ N) (s : ℂ) (hs : 1 < s.re)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    primitiveComplexEisenstein s (degeneracyDiagonal d d.pos • (γ • z)) =
      primitiveComplexEisenstein s (degeneracyDiagonal d d.pos • z) := by
  have hlevel : 0 < N / (d : ℕ) := Nat.div_pos (Nat.le_of_dvd hN hd) d.pos
  have hmul : N / (d : ℕ) * (d : ℕ) = N := Nat.div_mul_cancel hd
  exact scaled_function_gamma0_invariant (N / (d : ℕ)) d hlevel d.pos
    (primitiveComplexEisenstein s) (fun g _ w => primitiveComplexEisenstein_SL2_invariant s hs g w)
    γ (by simpa only [hmul] using hγ) z

end ImbalancedChen.Part3.PrimitiveEisensteinParameterAutomorphy
end
