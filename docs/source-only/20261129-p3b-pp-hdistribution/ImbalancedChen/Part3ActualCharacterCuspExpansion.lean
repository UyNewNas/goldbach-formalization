import ImbalancedChen.Part3ActualCharacterCuspRowReduction
import ImbalancedChen.Part3ActualNativeCuspRowClasses

/-! Original oldform expansion on its initial half-plane, on the exact
signed primitive-row classes of the positive level. -/
namespace ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup EisensteinSeries UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open PrimitiveEisensteinParameterAnalytic PrimitiveRealEisensteinAutomorphy
open CharacterEisensteinRowAction
open ActualCharacterCuspRowReduction20261110 OriginalCharacterPairDilation20261102s
open Gamma0ParabolicBottomRow20261025a Gamma0GeneralCuspWidth20261025a
open NativeAllCuspEisenstein20261026b

private def fiberEquiv {N : ℕ} (x : CuspRowClass N) :
    {v : PrimitivePair // rowClass N v = x} ≃ AllowedPair N (classFrame x) where
  toFun v := ⟨v.1,(classFrame_fiber x v.1).mpr v.2⟩
  invFun v := ⟨v.1,(classFrame_fiber x v.1).mp v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cuspCoefficient {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (B : ℕ+)
    (N : ℕ) (g : SL(2,ℤ)) (s : ℂ) : ℂ :=
  rowWeight χ (q*(B : ℕ)) (Nat.mul_pos hq B.pos) (matrixRow g⁻¹) s *
    Complex.exp (s*(Real.log (cuspWidth N g : ℝ) : ℂ))

/-- The factor w^s converts the existing (1/w)^s-normalized parabolic seed.
At the actual first column (a,c), the inverse row is (-c,a). Its gcd and
character evaluations use signed integer quotients, including the axes. -/
theorem cuspCoefficient_explicit {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (B : ℕ+) (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) (s : ℂ) :
    let p := q*(B : ℕ)
    let h := (g 1 0).gcd (p : ℤ)
    cuspCoefficient hq χ B N g s =
      characterWeight χ (-(g 1 0)/(h : ℤ)) ((p : ℤ)*g 0 0/(h : ℤ)) *
        Complex.exp (s*(Real.log (((h : ℝ)^2/(p : ℝ))*(cuspWidth N g : ℝ)) : ℂ)) := by
  let p := q*(B : ℕ)
  let v := matrixRow g⁻¹
  have hp : 0 < p := Nat.mul_pos hq B.pos
  have hC : v.1 0 = -(g 1 0) := by simp [v,matrixRow,bottomRow,SL2_inv_expl]
  have hD : v.1 1 = g 0 0 := by simp [v,matrixRow,bottomRow,SL2_inv_expl]
  have hg : backContent p v = (g 1 0).gcd (p : ℤ) := by
    simp only [backContent_eq_gcd,hC,Int.gcd_eq_natAbs,Int.natAbs_neg]
  have hk : 0 < backContent p v := content_pos Nat.zero_lt_one hp _
  have hkZ : (backContent p v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h₀ : (backPair p hp v).1 0 = -(g 1 0)/(backContent p v : ℤ) := by
    rw [← hC,← (backPair_coordinates p hp v).1,Int.mul_ediv_cancel_left _ hkZ]
  have h₁ : (backPair p hp v).1 1 = (p : ℤ)*g 0 0/(backContent p v : ℤ) := by
    rw [← hD,← (backPair_coordinates p hp v).2,Int.mul_ediv_cancel_left _ hkZ]
  have hr : 0 < rowScale p v := div_pos (sq_pos_of_pos (by exact_mod_cast hk)) (by exact_mod_cast hp)
  have hw : 0 < (cuspWidth N g : ℝ) := by exact_mod_cast cuspWidth_pos N hN g
  change primitiveWeight χ (backPair p hp v)*Complex.exp (s*(Real.log (rowScale p v) : ℂ))*
      Complex.exp (s*(Real.log (cuspWidth N g : ℝ) : ℂ)) = _
  rw [mul_assoc,← Complex.exp_add,← mul_add,← Complex.ofReal_add,← Real.log_mul hr.ne' hw.ne',
    primitiveWeight,h₀,h₁,rowScale,hg]

private theorem class_tsum {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (B : ℕ+)
    (N : ℕ) (hN : 0 < N) (hle : q^2*(B : ℕ) ∣ N)
    (s : ℂ) (_hs : 1 < s.re) (z : ℍ) (x : CuspRowClass N) :
    (1/2 : ℂ) * (∑' v : {v : PrimitivePair // rowClass N v = x},
      rowWeight χ (q*(B : ℕ)) (Nat.mul_pos hq B.pos) v.1 s * complexSeed z v.1 s) =
      cuspCoefficient hq χ B N (classFrame x) s * cuspEisenstein N (classFrame x) s z := by
  let p := q*(B : ℕ)
  have hp : 0 < p := Nat.mul_pos hq B.pos
  let g := classFrame x
  have hg (v : AllowedPair N g) : rowWeight χ p hp v.1 s =
      rowWeight χ p hp (matrixRow g⁻¹) s := by
    obtain ⟨γ,hγ⟩ := v.2
    have hpair : primitivePairEquiv (γ : SL(2,ℤ)) (matrixRow g⁻¹) = v.1 := by
      rw [← matrixRow_mul]
      exact Subtype.ext hγ
    rw [← hpair,rowWeight_invariant hq χ B N hle]
  have hf : (∑' v : {v : PrimitivePair // rowClass N v = x},
      rowWeight χ p hp v.1 s*complexSeed z v.1 s) =
      rowWeight χ p hp (matrixRow g⁻¹) s*∑' v : AllowedPair N g, complexSeed z v.1 s := by
    calc
      _ = ∑' v : AllowedPair N g, rowWeight χ p hp v.1 s*complexSeed z v.1 s :=
        (fiberEquiv x).tsum_eq _
      _ = _ := by simp_rw [hg]; rw [tsum_mul_left]
  have hw : Complex.exp (s*(Real.log (cuspWidth N g : ℝ) : ℂ))*widthFactor N g s = 1 := by
    rw [widthFactor,← Complex.exp_add]
    simp
  change (1/2 : ℂ)*_ = cuspCoefficient hq χ B N g s*cuspEisenstein N g s z
  rw [hf,cuspEisenstein_eq_widthFactor_mul N hN g,cuspCoefficient]
  linear_combination -(1/2 : ℂ)*rowWeight χ p hp (matrixRow g⁻¹) s*
    (∑' v : AllowedPair N g,complexSeed z v.1 s)*hw

/-- Exact finite expansion of every legal genuine oldform into the
normalized, pairwise inequivalent parabolic functions at the same level.
No scattering coefficient, additive completeness or formal norm is assumed. -/
theorem actual_oldform_eq_finite_cusp_sum {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (B : ℕ+) (N : ℕ) [NeZero N] (hle : q^2*(B : ℕ) ∣ N)
    (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    characterLatticeOldform hq χ B s z =
      ∑ x : CuspRowClass N, cuspCoefficient hq χ B N (classFrame x) s *
        cuspEisenstein N (classFrame x) s z := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf := ((original_row_summable hq χ B s hs z).hasSum.tsum_fiberwise (rowClass N)).tsum_eq
  rw [original_row_expansion,← hf,tsum_fintype,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => class_tsum hq χ B N hN hle s hs z x)

/-- The index in this equality is the existing native cusp quotient
itself. Its finiteness comes from the genuine arithmetic subgroup. -/
theorem actual_oldform_eq_native_cusps {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (B : ℕ+) (N : ℕ) [NeZero N] (hle : q^2*(B : ℕ) ∣ N)
    (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    characterLatticeOldform hq χ B s z =
      ∑' a : NativeCusps N, cuspCoefficient hq χ B N (classFrame ((nativeCuspEquiv N).symm a)) s *
        cuspEisenstein N (classFrame ((nativeCuspEquiv N).symm a)) s z := by
  rw [(nativeCuspEquiv N).symm.tsum_eq (fun x => cuspCoefficient hq χ B N (classFrame x) s *
    cuspEisenstein N (classFrame x) s z),tsum_fintype]
  exact actual_oldform_eq_finite_cusp_sum hq χ B N hle s hs z

end
end ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110
