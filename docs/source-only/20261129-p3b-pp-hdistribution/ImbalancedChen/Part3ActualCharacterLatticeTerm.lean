import ImbalancedChen.Part3CharacterEisensteinSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs

/-! Literal unrestricted character lattice, its absolute convergence,
and the vanishing row at the zero first coordinate. -/

namespace ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110

noncomputable section
open Complex Set EisensteinSeries UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
open RealEisensteinSeedConvergence PrimitiveEisensteinParameterAnalytic
open CharacterEisensteinSeries CharacterEisensteinRowAction

abbrev Vec := Fin 2 → ℤ

def latticeBase (z : ℍ) (v : Vec) : ℝ :=
  z.im / ‖(v 0 : ℂ)*(z : ℂ) + (v 1 : ℂ)‖^2

theorem latticeBase_pos (z : ℍ) {v : Vec} (hv : v ≠ 0) : 0 < latticeBase z v := by
  have hn : (fun i : Fin 2 => (v i : ℝ)) ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi : (v i : ℝ) = 0 := congrFun h i
    change v i = 0
    exact_mod_cast hi
  have hlin : (v 0 : ℂ)*(z : ℂ) + (v 1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_intCast] using UpperHalfPlane.linear_ne_zero z hn
  exact div_pos z.im_pos (sq_pos_of_pos (norm_pos_iff.mpr hlin))

def latticeSeed (z : ℍ) (s : ℂ) (v : Vec) : ℂ :=
  if v = 0 then 0 else Complex.exp (s * (Real.log (latticeBase z v) : ℂ))

def latticeTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) (v : Vec) : ℂ :=
  characterWeight χ (v 0) (v 1) * latticeSeed z s v

theorem norm_latticeSeed (z : ℍ) (s : ℂ) (hs : 1 < s.re) (v : Vec) :
    ‖latticeSeed z s v‖ = seed s.re z v := by
  by_cases hv : v = 0
  · subst v
    simp [latticeSeed, seed, Real.zero_rpow (by linarith : -(2*s.re) ≠ 0)]
  · have hp := latticeBase_pos z hv
    have hpow : (‖(v 0 : ℂ)*(z : ℂ) + (v 1 : ℂ)‖^2) ^ s.re =
        ‖(v 0 : ℂ)*(z : ℂ) + (v 1 : ℂ)‖ ^ (2*s.re) := by
      rw [← Real.rpow_natCast _ 2]
      exact (Real.rpow_mul (norm_nonneg ((v 0 : ℂ)*(z : ℂ) + (v 1 : ℂ))) 2 s.re).symm
    rw [latticeSeed, if_neg hv, Complex.norm_exp]
    calc
      _ = (latticeBase z v) ^ s.re := by
        rw [Real.rpow_def_of_pos hp]
        simp [Complex.mul_re, mul_comm]
      _ = _ := by
        rw [latticeBase, Real.div_rpow z.im_pos.le (sq_nonneg _) s.re, hpow, seed_eq_quotient]

theorem latticeTerm_norm_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun v : Vec => ‖latticeTerm χ z s v‖) := by
  apply (seed_summable s.re hs z).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v
  rw [latticeTerm, norm_mul, ← norm_latticeSeed z s hs v]
  exact mul_le_of_le_one_left (norm_nonneg _) (characterWeight_norm_le_one χ _ _)

def latticeG {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (s : ℂ) (w : ℍ) : ℂ :=
  (1/2 : ℂ) * ∑' v : Vec, latticeTerm χ (scaledPoint q hq w) s v

theorem latticeTerm_zero_first {q : ℕ} (h1 : q ≠ 1) (χ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) (d : ℤ) :
    latticeTerm χ z s ![(0 : ℤ), d] = 0 := by
  simp [latticeTerm, characterWeight, χ.map_zero' h1]

theorem latticeTerm_zero_row {q : ℕ} (h1 : q ≠ 1) (χ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) :
    (∑' d : ℤ, latticeTerm χ z s ![(0 : ℤ), d]) = 0 := by
  simp_rw [latticeTerm_zero_first h1 χ z s, tsum_zero]

end
end ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110
