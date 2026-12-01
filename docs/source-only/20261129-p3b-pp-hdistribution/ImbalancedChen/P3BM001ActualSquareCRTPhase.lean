import ImbalancedChen.Part3ComplexCRTConsumer
import ImbalancedChen.Part3CompletedReciprocalWeil
import ImbalancedChen.Part3PhysicalSmoothReciprocalPoisson

/-!
# The physical additive phase of the clean actual S3 CRT row

The chosen CRT representative gives the two physical reciprocal
characters in the frozen E3 integrand. Both denominators stay explicit.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open OriginalSmoothPoissonTail (inverseResidue)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (reciprocalPhase)

private theorem squareInverseResidue_spec {m n : ℕ} [NeZero m] (hn : n.Coprime m) :
    Int.ModEq (m : ℤ) ((n : ℤ) * inverseResidue m n) 1 := by
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one, inverseResidue,
    ZMod.natCast_zmod_val] using
    ZMod.mul_inv_of_unit (n : ZMod m) ((ZMod.isUnit_iff_coprime n m).mpr hn)

/-- On the clean row, the constructed CRT representative is congruent
to the physical sum of the two reciprocal residues. -/
theorem squareCRT_residue_modEq_reciprocal (ell r s n₁ n₂ : ℕ)
    [NeZero (ell * r)] [NeZero s] (a : ℤ) (hs : (ell * r).Coprime s)
    (hn₁ : n₁.Coprime (ell * r)) (hn₂ : n₂.Coprime (ell * s)) (hc : Nat.ModEq ell n₁ n₂) :
    Int.ModEq ((ell * r * s : ℕ) : ℤ)
      (ComplexCRT.residue (ell * r) (ell * s) n₁ n₂ a)
      (a * ((s : ℤ) * inverseResidue (ell * r) (n₁ * s : ℕ) +
        ((ell * r : ℕ) : ℤ) * inverseResidue s (n₂ * (ell * r) : ℕ))) := by
  let M := ell * r
  let i := inverseResidue M (n₁ * s : ℕ)
  let j := inverseResidue s (n₂ * M : ℕ)
  let b := a * ((s : ℤ) * i + (M : ℤ) * j)
  have hrs : r.Coprime s := (Nat.coprime_mul_iff_left.mp hs).2
  have he : ell.Coprime s := (Nat.coprime_mul_iff_left.mp hs).1
  have hgc : M.gcd (ell * s) = ell := by
    dsimp only [M]
    rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one]
  have hlcm : M.lcm (ell * s) = M * s := by
    dsimp only [M]
    rw [Nat.lcm_mul_left, hrs.lcm_eq_mul, Nat.mul_assoc]
  have hcompat : ComplexCRT.Compatible M (ell * s) n₁ n₂ :=
    ⟨hn₁, hn₂, by simpa only [hgc] using hc⟩
  have hinv₁ : Int.ModEq (M : ℤ) (((n₁ * s : ℕ) : ℤ) * i) 1 :=
    squareInverseResidue_spec (hn₁.mul_left hs.symm)
  have h₂s : n₂.Coprime s := (Nat.coprime_mul_iff_right.mp hn₂).2
  have hinv₂ : Int.ModEq (s : ℤ) (((n₂ * M : ℕ) : ℤ) * j) 1 :=
    squareInverseResidue_spec (h₂s.mul_left hs)
  have hb₁ : Int.ModEq (M : ℤ) (b * n₁) a := by
    have hz : Int.ModEq (M : ℤ) ((M : ℤ) * (a * (n₁ : ℤ) * j)) 0 :=
      Int.modEq_zero_iff_dvd.mpr ⟨a * (n₁ : ℤ) * j, rfl⟩
    calc
      b * (n₁ : ℤ) = a * ((((n₁ * s : ℕ) : ℤ)) * i) + (M : ℤ) * (a * n₁ * j) := by
        dsimp only [b]
        push_cast
        ring
      _ ≡ a * 1 + 0 [ZMOD M] := (hinv₁.mul_left a).add hz
      _ = a := by ring
  have hb₂s : Int.ModEq (s : ℤ) (b * n₂) a := by
    have hz : Int.ModEq (s : ℤ) ((s : ℤ) * (a * (n₂ : ℤ) * i)) 0 :=
      Int.modEq_zero_iff_dvd.mpr ⟨a * (n₂ : ℤ) * i, rfl⟩
    calc
      b * (n₂ : ℤ) = a * ((((n₂ * M : ℕ) : ℤ)) * j) + (s : ℤ) * (a * n₂ * i) := by
        dsimp only [b]
        push_cast
        ring
      _ ≡ a * 1 + 0 [ZMOD s] := (hinv₂.mul_left a).add hz
      _ = a := by ring
  have hb₂ell : Int.ModEq (ell : ℤ) (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr hc).symm.mul_left b).trans
      (hb₁.of_dvd (by exact_mod_cast dvd_mul_right ell r))
  have hb₂ : Int.ModEq ((ell * s : ℕ) : ℤ) (b * n₂) a := by
    simpa only [Int.lcm, Int.natAbs_natCast, he.lcm_eq_mul] using
      (Int.modEq_and_modEq_iff_modEq_lcm (a := b * (n₂ : ℤ)) (b := a)
        (m := (ell : ℤ)) (n := (s : ℤ))).mp ⟨hb₂ell, hb₂s⟩
  have hrep := ((ComplexCRT.residue_spec a hcompat).2.2 b).mp ⟨hb₁, hb₂⟩
  simpa only [hlcm, M, b, i, j] using hrep.symm

/-- The additive character of the actual CRT progression is precisely
the two physical reciprocal phases of the E3 integrand. -/
theorem squareCRT_stdAddChar_eq_reciprocal (ell r s n₁ n₂ : ℕ)
    [NeZero (ell * r)] [NeZero s] (a h : ℤ) (hs : (ell * r).Coprime s)
    (hn₁ : n₁.Coprime (ell * r)) (hn₂ : n₂.Coprime (ell * s)) (hc : Nat.ModEq ell n₁ n₂) :
    ZMod.stdAddChar ((h : ZMod (ell * r * s)) *
      (ComplexCRT.residue (ell * r) (ell * s) n₁ n₂ a : ZMod (ell * r * s))) =
      reciprocalPhase (ell * r) (a * h) ((n₁ * s : ℕ) : ZMod (ell * r)) *
        reciprocalPhase s (a * h) ((n₂ * (ell * r) : ℕ) : ZMod s) := by
  let M := ell * r
  let i := inverseResidue M (n₁ * s : ℕ)
  let j := inverseResidue s (n₂ * M : ℕ)
  let b := a * ((s : ℤ) * i + (M : ℤ) * j)
  have hcast : (ComplexCRT.residue M (ell * s) n₁ n₂ a : ZMod (M * s)) = (b : ZMod (M * s)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      (squareCRT_residue_modEq_reciprocal ell r s n₁ n₂ a hs hn₁ hn₂ hc)
  have h₁ : (n₁ * s).Coprime M := hn₁.mul_left hs.symm
  have h₂ : (n₂ * M).Coprime s := (Nat.coprime_mul_iff_right.mp hn₂).2.mul_left hs
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  change ZMod.stdAddChar ((h : ZMod (M * s)) *
      (ComplexCRT.residue M (ell * s) n₁ n₂ a : ZMod (M * s))) = _
  rw [hcast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [reciprocalPhase_nat_eq_fourier, if_pos h₁, reciprocalPhase_nat_eq_fourier, if_pos h₂]
  have hadd (x y : UnitAddCircle) : fourier 1 (x + y) = fourier 1 x * fourier 1 y := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hangle :
      ((a * h : ℤ) : ℝ) * ((((n₁ * s : ℕ) : ZMod M)⁻¹).val : ℝ) / (M : ℝ) +
        ((a * h : ℤ) : ℝ) * ((((n₂ * M : ℕ) : ZMod s)⁻¹).val : ℝ) / (s : ℝ) =
      ((h * b : ℤ) : ℝ) / ((M * s : ℕ) : ℝ) := by
    dsimp only [b, i, j, inverseResidue]
    push_cast
    field_simp [hM0, hs0]
  rw [← hadd, ← AddCircle.coe_add, hangle, fourier_coe_apply]
  congr 1
  push_cast
  ring

end

end ImbalancedChen.Part3.M001
