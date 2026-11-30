import ImbalancedChen.P3BActualPairRowInterval
import ImbalancedChen.P4BLabelledPairDictionary
import MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVCharacterOrthogonality

/-! Exact primitive mean subtraction on the actual sharp rank-two
source. No total-mass substitution or logarithmic-integral mean is
used in this identity. -/
namespace ImbalancedChen.P3BSubhalfExactCharacter
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators
open Part3 P4BLabelledPairDictionary

def pairDelta (b : ℝ) (N : ℕ) (T : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ realHalfProductPairs b N T,
    ((if Nat.ModEq q (p.1*p.2) N then (1:ℝ) else 0) -
     (if (p.1*p.2).Coprime q then (1:ℝ) else 0)/(q.totient:ℝ))

/-- Both the residue and coprime mean are the literal ones in PP. -/
theorem signedError_eq_pairDelta (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : Finset ℕ) (rho : ℕ→ℝ) :
    primeProductSignedError 2 N N Q rho (W b N T) =
      ∑ q ∈ Q,rho q*pairDelta b N T q := by
  unfold primeProductSignedError
  apply sum_congr rfl
  intro q hq
  congr 1
  let F (m : ℕ) : ℝ :=
    (if Nat.ModEq q m N then 1 else 0) -
      (if m.Coprime q then 1 else 0)/(q.totient:ℝ)
  change (∑ t ∈ labelledPrimeTuples 2 N,W b N T t * F (labelledProduct t)) =
    ∑ p ∈ realHalfProductPairs b N T,F (p.1*p.2)
  rw [sum_labelled_W_eq_source b N T F,sum_pairs_eq_source b N T F]

private theorem principal_eval (q n : ℕ) :
    (1:DirichletCharacter ℂ q) (n:ZMod q) =
      if n.Coprime q then 1 else 0 := by
  change (if IsUnit (n:ZMod q) then 1 else 0)=_
  simp only [ZMod.isUnit_iff_coprime]

/-- The principal character is exactly the finite coprime indicator.
This identity is also valid for nonunit source products. -/
theorem kernel_eq_nonprincipal {q a n : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    ((if Nat.ModEq q n a then (1:ℂ) else 0) -
      (if n.Coprime q then (1:ℂ) else 0)/(q.totient:ℂ)) =
      (q.totient:ℂ)⁻¹*
        ∑ χ ∈ nonprincipalCharacters q, star (χ (a:ZMod q))*χ (n:ZMod q) := by
  have hφ : (q.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hau : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hall : (if Nat.ModEq q n a then (1:ℂ) else 0) =
      (q.totient:ℂ)⁻¹*∑ χ:DirichletCharacter ℂ q, star (χ (a:ZMod q))*χ (n:ZMod q) := by
    have heq : (∑ χ:DirichletCharacter ℂ q, star (χ (a:ZMod q))*χ (n:ZMod q)) =
        ∑ χ:DirichletCharacter ℂ q, χ (n:ZMod q)*star (χ (a:ZMod q)) := by
      exact sum_congr rfl fun χ _=>mul_comm _ _
    rw [heq,charOrthSum hq]
    by_cases he : (n:ZMod q)=(a:ZMod q)
    · have hm := (ZMod.natCast_eq_natCast_iff n a q).mp he
      simp [hm,he,hau,hφ]
    · have hm : ¬Nat.ModEq q n a := fun h=>he ((ZMod.natCast_eq_natCast_iff n a q).mpr h)
      simp [he,hm]
  rw [hall,sum_allCharacters_eq_principal_add_nonprincipal,
    principal_eval q a,if_pos ha,star_one,one_mul,principal_eval q n]
  ring

/-- Exact complex character expansion of the REAL signed PP summand. -/
theorem pairDelta_eq_nonprincipal (b : ℝ) (N : ℕ) (T : ℝ) {q : ℕ}
    (hq : 0<q) (ha : N.Coprime q) :
    (pairDelta b N T q:ℂ) =
      (q.totient:ℂ)⁻¹*
        ∑ χ ∈ nonprincipalCharacters q,
          star (χ (N:ZMod q)) * ∑ p ∈ realHalfProductPairs b N T, χ ((p.1*p.2:ℕ):ZMod q) := by
  unfold pairDelta
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  simp_rw [kernel_eq_nonprincipal hq ha]
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro χ hχ
  rw [mul_sum]

/-- No main-term error remains in this absolute character majorant. -/
theorem abs_pairDelta_le_character (b : ℝ) (N : ℕ) (T : ℝ) {q : ℕ}
    (hq : 0<q) (ha : N.Coprime q) :
    |pairDelta b N T q| ≤ (q.totient:ℝ)⁻¹*
      ∑ χ ∈ nonprincipalCharacters q,
        ‖∑ p ∈ realHalfProductPairs b N T, χ ((p.1*p.2:ℕ):ZMod q)‖ := by
  calc
    _ = ‖(pairDelta b N T q:ℂ)‖ := by simp [Real.norm_eq_abs]
    _ = _ * ‖∑ χ ∈ nonprincipalCharacters q, star (χ (N:ZMod q))*
        ∑ p ∈ realHalfProductPairs b N T,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      rw [pairDelta_eq_nonprincipal b N T hq ha,norm_mul,norm_inv,Complex.norm_natCast]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul,norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- Uniform coefficient-bound transfer. The physical support and the
signed coefficients are not replaced by another sieve. -/
theorem abs_signedError_le_character_pool (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : ℕ) (S : Finset ℕ) (rho : ℕ→ℝ)
    (hS : S ⊆ Icc 1 Q) (hcop : ∀ q ∈ S,N.Coprime q)
    (hrho : ∀ q ∈ S,|rho q| ≤ 1) :
    |primeProductSignedError 2 N N S rho (W b N T)| ≤ ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹*
        ∑ χ ∈ nonprincipalCharacters q,
          ‖∑ p ∈ realHalfProductPairs b N T, χ ((p.1*p.2:ℕ):ZMod q)‖ := by
  rw [signedError_eq_pairDelta]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ S,(q.totient:ℝ)⁻¹*
        ∑ χ ∈ nonprincipalCharacters q,
          ‖∑ p ∈ realHalfProductPairs b N T, χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      apply sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hrho q hq)).trans
        (abs_pairDelta_le_character b N T (mem_Icc.mp (hS hq)).1 (hcop q hq))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>by positivity)

end
end ImbalancedChen.P3BSubhalfExactCharacter
