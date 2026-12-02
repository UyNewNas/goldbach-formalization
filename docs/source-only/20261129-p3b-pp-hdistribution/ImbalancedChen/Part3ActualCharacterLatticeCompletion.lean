import ImbalancedChen.Part3ActualCharacterLatticeTerm
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! Young (3.8), weight zero and trivial nebentypus. This is the actual
primitive-to-unrestricted character sum, including the factor L(2s,chi²). -/
namespace ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110

noncomputable section
open Complex Set EisensteinSeries UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
open RealEisensteinSeedConvergence PrimitiveEisensteinParameterAnalytic
open CharacterEisensteinSeries CharacterEisensteinRowAction

private theorem primitive_ne_zero (v : PrimitivePair) : v.val ≠ 0 := by
  intro hv
  have h : (v.1 0).gcd (v.1 1) = 1 := v.2.2
  simp [hv] at h

private theorem smul_seed (z : ℍ) (s : ℂ) {a : ℕ} (ha : 0 < a) (v : PrimitivePair) :
    latticeSeed z s (a • v.val) = (a : ℂ) ^ (-(2*s)) * complexSeed z v s := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hv : (a • v.val : Vec) ≠ 0 := by
    intro h
    apply primitive_ne_zero v
    ext i
    have hi := congrFun h i
    simpa [Pi.smul_apply, nsmul_eq_mul, ha.ne'] using hi
  have hlin : (((a • v.val : Vec) 0 : ℤ) : ℂ)*(z : ℂ) +
      (((a • v.val : Vec) 1 : ℤ) : ℂ) =
      (a : ℂ) * ((v.val 0 : ℂ)*(z : ℂ) + (v.val 1 : ℂ)) := by
    simp [Pi.smul_apply]
    ring
  have hb : latticeBase z (a • v.val) = positiveBase z v / (a : ℝ)^2 := by
    rw [latticeBase, hlin, norm_mul, Complex.norm_natCast, mul_pow, positiveBase]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hlog : Complex.log (a : ℂ) = (Real.log (a : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log haR.le).symm
  rw [latticeSeed, if_neg hv, hb, Real.log_div (positiveBase_pos z v).ne'
    (pow_ne_zero _ haR.ne'), Real.log_pow, complexSeed, Complex.cpow_def_of_ne_zero haC,
    hlog, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private def dirichletTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (a : ℕ) : ℂ :=
  LSeries.term (fun n : ℕ => (χ^2) (n : ZMod q)) (2*s) a

private theorem scaled_latticeTerm {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (w : ℍ) (s : ℂ) {a : ℕ} (ha : 0 < a) (v : PrimitivePair) :
    latticeTerm χ (scaledPoint q hq w) s (a • v.val) =
      dirichletTerm χ s a * characterSeed hq χ w v s := by
  have hχ : characterWeight χ ((a • v.val : Vec) 0) ((a • v.val : Vec) 1) =
      (χ^2) (a : ZMod q) * primitiveWeight χ v := by
    simp only [primitiveWeight, characterWeight, Pi.smul_apply, nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, map_mul, pow_two, MulChar.mul_apply]
    ring
  rw [latticeTerm, hχ, smul_seed _ _ ha, dirichletTerm, LSeries.term_of_ne_zero ha.ne',
    characterSeed, Complex.cpow_neg]
  ring

private theorem gcd_sum {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (w : ℍ) (s : ℂ) (a : ℕ) :
    (∑' v : gammaSet 1 a 0, latticeTerm χ (scaledPoint q hq w) s v.val) =
      dirichletTerm χ s a * ∑' v : PrimitivePair, characterSeed hq χ w v s := by
  by_cases ha : a = 0
  · subst a
    have hv (v : gammaSet 1 0 0) : v.val = 0 := by
      simpa only [zero_smul] using gammaSet_eq_gcd_mul_divIntMap v.property
    simp [hv, latticeTerm, latticeSeed, dirichletTerm]
  · let _ : NeZero a := ⟨ha⟩
    rw [← tsum_mul_left]
    rw [← (gammaSetDivGcdEquiv a).tsum_eq (fun v : PrimitivePair =>
      dirichletTerm χ s a * characterSeed hq χ w v s)]
    apply tsum_congr
    intro v
    have hv : v.val = a • (gammaSetDivGcdEquiv a v).val :=
      gammaSet_eq_gcd_mul_divIntMap v.property
    calc
      _ = latticeTerm χ (scaledPoint q hq w) s (a • (gammaSetDivGcdEquiv a v).val) :=
        congrArg _ hv
      _ = _ := scaled_latticeTerm hq χ w s (Nat.pos_of_ne_zero ha) _

private theorem latticeSum_gcd {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (w : ℍ) (s : ℂ) (hs : 1 < s.re) :
    (∑' v : Vec, latticeTerm χ (scaledPoint q hq w) s v) =
      (∑' a : ℕ, dirichletTerm χ s a) * ∑' v : PrimitivePair, characterSeed hq χ w v s := by
  let f : Vec → ℂ := latticeTerm χ (scaledPoint q hq w) s
  let e := gammaSetDivGcdSigmaEquiv.symm
  have hsum : Summable f := (latticeTerm_norm_summable χ (scaledPoint q hq w) s hs).of_norm
  have hproj (p : Σ a : ℕ, gammaSet 1 a 0) : e p = p.2.val :=
    gammaSetDivGcdSigmaEquiv_symm_eq p
  have hf_comp : Summable (f ∘ e) := e.summable_iff.mpr hsum
  have hf : Summable (fun p : Σ a : ℕ, gammaSet 1 a 0 => f p.2.val) :=
    hf_comp.congr (fun p => congrArg f (hproj p))
  have he : (∑' v : Vec, f v) = ∑' p : Σ a : ℕ, gammaSet 1 a 0, f p.2.val := by
    calc
      _ = ∑' p : Σ a : ℕ, gammaSet 1 a 0, f (e p) := (e.tsum_eq f).symm
      _ = _ := tsum_congr (fun p => congrArg f (hproj p))
  have hσ : (∑' p : Σ a : ℕ, gammaSet 1 a 0, f p.2.val) =
      ∑' a : ℕ, ∑' v : gammaSet 1 a 0, f v.val := hf.tsum_sigma
  let B : ℂ := ∑' v : PrimitivePair, characterSeed hq χ w v s
  have hfib (a : ℕ) : (∑' v : gammaSet 1 a 0, f v.val) = dirichletTerm χ s a * B := by
    exact gcd_sum hq χ w s a
  have hB : (∑' a : ℕ, dirichletTerm χ s a * B) = (∑' a : ℕ, dirichletTerm χ s a) * B :=
    tsum_mul_right
  exact he.trans (hσ.trans ((tsum_congr hfib).trans hB))

private theorem dirichletTerm_tsum_eq_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    (∑' a : ℕ, dirichletTerm χ s a) = (χ^2).LFunction (2*s) := by
  have h2 : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  change LSeries (fun n : ℕ => (χ^2) (n : ZMod q)) (2*s) = _
  exact (DirichletCharacter.LFunction_eq_LSeries (χ^2) h2).symm

/-- The literal full character lattice sum equals the native Dirichlet L
factor times the existing genuine primitive automorphic function. -/
theorem latticeG_eq_LFunction_mul {q : ℕ} [NeZero q] (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (w : ℍ) (s : ℂ) (hs : 1 < s.re) :
    latticeG hq χ s w = (χ^2).LFunction (2*s) * characterEisenstein hq χ s w := by
  calc
    _ = (1/2 : ℂ) * ((∑' a : ℕ, dirichletTerm χ s a) *
        ∑' v : PrimitivePair, characterSeed hq χ w v s) :=
      congrArg (fun x : ℂ => (1/2 : ℂ) * x) (latticeSum_gcd hq χ w s hs)
    _ = _ := by
      rw [dirichletTerm_tsum_eq_LFunction χ s hs, characterEisenstein]
      exact mul_left_comm _ _ _

end
end ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110
